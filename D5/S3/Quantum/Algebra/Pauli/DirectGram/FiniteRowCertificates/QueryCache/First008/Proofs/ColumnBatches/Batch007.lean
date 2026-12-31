/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch007
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch007.coefficient_0514_0200
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0514_0200 :
    rowColumnCheck integerGrams directData pair0514 200 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair0200
    200 pair_query0200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair0200
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair0200
      8 14 3 5 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0514.permutations pair_query0200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair0200
        514 200 140 2 10 9 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query0200
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 5 14
        196 2 10 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0539 ordered_query0349
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 3 14
        72 2 20 9 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0541 ordered_query0215
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 3 5 8
        72 2 18 25 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query0941 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 5 3 8
        196 2 26 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0943 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0514_0514 :
    rowColumnCheck integerGrams directData pair0514 514 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair0514
    514 pair_query0514.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair0514
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair0514
      8 14 8 14 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0514.permutations pair_query0514.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair0514
        514 514 140 2 10 10 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query0514
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 14 14
        0 0 8 14 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query0952
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 8 14
        140 2 20 20 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0550 ordered_query0550
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 8 14 8
        140 2 25 25 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query0946 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 14 8 8
        0 0 14 8 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0952 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0946 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0514_0573 :
    rowColumnCheck integerGrams directData pair0514 573 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair0573
    573 pair_query0573.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair0573
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair0573
      8 14 9 15 0
      0 0 0 0
      pair_query0514.permutations pair_query0573.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair0573
        514 573 140 2 10 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query0573
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 15 14
        8 1 2 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query1019
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 9 14
        132 2 20 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0551 ordered_query0617
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 9 15 8
        132 2 26 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0947 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 15 9 8
        8 1 23 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0953 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0932 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0514_0627 :
    rowColumnCheck integerGrams directData pair0514 627 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair0627
    627 pair_query0627.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair0627
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair0627
      8 14 10 12 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query0514.permutations pair_query0627.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair0627
        514 627 140 2 10 11 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query0627
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 12 14
        136 1 2 3 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query0818
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 10 14
        4 1 20 22 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0548 ordered_query0684
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0822 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 10 12 8
        4 1 32 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0948 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 12 10 8
        136 1 13 12 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query0950 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0532 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_0514_0684 :
    rowColumnCheck integerGrams directData pair0514 684 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair0684
    684 pair_query0684.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair0684
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair0684
      8 14 11 13 0
      0 0 0 0
      pair_query0514.permutations pair_query0684.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair0684
        514 684 140 2 10 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query0684
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 13 14
        128 1 2 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query0885
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 11 14
        12 2 20 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0549 ordered_query0751
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 11 13 8
        12 2 26 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0949 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 13 11 8
        128 1 23 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0951 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0932 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0514_1055 :
    rowColumnCheck integerGrams directData pair0514 1055 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair1055
    1055 pair_query1055.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair1055
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair1055
      8 14 18 20 0
      0 0 0 0
      pair_query0514.permutations pair_query1055.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair1055
        514 1055 140 2 10 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query1055
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 18 20 14
        206 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0554 ordered_query1354
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 18 14
        66 2 8 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query1220
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 18 20 8
        66 2 3 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0956 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 20 18 8
        206 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0958 ordered_query1214
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0514_1377 :
    rowColumnCheck integerGrams directData pair0514 1377 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair1377
    1377 pair_query1377.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair1377
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair1377
      8 14 25 27 0
      0 0 0 0
      pair_query0514.permutations pair_query1377.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair1377
        514 1377 140 2 10 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query1377
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 25 27 14
        238 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0561 ordered_query1823
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 25 14
        98 2 8 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query1689
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 25 27 8
        98 2 3 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0963 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 27 25 8
        238 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0965 ordered_query1683
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0514_1650 :
    rowColumnCheck integerGrams directData pair0514 1650 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair1650
    1650 pair_query1650.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair1650
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair1650
      8 14 32 34 0
      0 0 0 0
      pair_query0514.permutations pair_query1650.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair1650
        514 1650 140 2 10 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query1650
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 32 34 14
        236 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0568 ordered_query2292
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 32 14
        96 2 8 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query2158
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 32 34 8
        96 2 3 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0970 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 34 32 8
        236 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0972 ordered_query2152
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0514_1874 :
    rowColumnCheck integerGrams directData pair0514 1874 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair1874
    1874 pair_query1874.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair1874
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair1874
      8 14 39 41 0
      0 0 0 0
      pair_query0514.permutations pair_query1874.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair1874
        514 1874 140 2 10 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query1874
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 39 41 14
        205 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0575 ordered_query2761
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 41 39 14
        65 2 8 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0577 ordered_query2627
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 39 41 8
        65 2 3 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0977 ordered_query2755
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 41 39 8
        205 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0979 ordered_query2621
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0514_2109 :
    rowColumnCheck integerGrams directData pair0514 2109 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair2109
    2109 pair_query2109.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair2109
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair2109
      8 14 49 51 0
      0 0 0 0
      pair_query0514.permutations pair_query2109.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair2109
        514 2109 140 2 10 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query2109
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 49 51 14
        221 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0585 ordered_query3431
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 51 49 14
        81 2 8 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0587 ordered_query3297
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 49 51 8
        81 2 3 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0987 ordered_query3425
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 51 49 8
        221 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0989 ordered_query3291
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0514_2244 :
    rowColumnCheck integerGrams directData pair0514 2244 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair2244
    2244 pair_query2244.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair2244
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair2244
      8 14 59 61 0
      0 0 0 0
      pair_query0514.permutations pair_query2244.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair2244
        514 2244 140 2 10 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query2244
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 59 61 14
        220 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0595 ordered_query4101
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 59 14
        80 2 8 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0597 ordered_query3967
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 59 61 8
        80 2 3 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0997 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 61 59 8
        220 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0999 ordered_query3961
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0515_0007 :
    rowColumnCheck integerGrams directData pair0515 7 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair0007
    7 pair_query0007.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair0007
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair0007
      8 15 0 7 0
      0 0 0 0
      pair_query0515.permutations pair_query0007.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair0007
        515 7 132 2 10 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query0007
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 7 15
        68 1 10 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0536 ordered_query0484
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0423 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 0 15
        192 2 20 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0543 ordered_query0015
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 0 7 8
        192 2 17 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1005 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 7 0 8
        68 1 33 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1012 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1320 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0515_0072 :
    rowColumnCheck integerGrams directData pair0515 72 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair0072
    72 pair_query0072.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair0072
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair0072
      8 15 1 6 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0515.permutations pair_query0072.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair0072
        515 72 132 2 10 9 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query0072
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 6 15
        76 2 10 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0537 ordered_query0417
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 1 15
        200 2 20 8 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0542 ordered_query0082
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 1 6 8
        200 2 19 25 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1006 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 6 1 8
        76 2 27 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1011 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0515_0136 :
    rowColumnCheck integerGrams directData pair0515 136 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair0136
    136 pair_query0136.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair0136
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair0136
      8 15 2 5 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0515.permutations pair_query0136.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair0136
        515 136 132 2 10 8 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query0136
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 5 15
        204 2 10 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0538 ordered_query0350
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 2 15
        72 2 20 8 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0541 ordered_query0149
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 2 5 8
        72 2 19 25 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1007 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 5 2 8
        204 2 27 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1010 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0515_0199 :
    rowColumnCheck integerGrams directData pair0515 199 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair0199
    199 pair_query0199.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair0199
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair0199
      8 15 3 4 0
      0 0 0 0
      pair_query0515.permutations pair_query0199.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair0199
        515 199 132 2 10 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query0199
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 4 15
        196 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0539 ordered_query0283
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 3 15
        64 1 20 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0540 ordered_query0216
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0803 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 3 4 8
        64 1 13 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1008 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 4 3 8
        196 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1009 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0515_0515 :
    rowColumnCheck integerGrams directData pair0515 515 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair0515
    515 pair_query0515.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair0515
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair0515
      8 15 8 15 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0515.permutations pair_query0515.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair0515
        515 515 132 2 10 10 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query0515
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 15 15
        0 0 8 15 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query1020
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 8 15
        132 2 20 20 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0551 ordered_query0551
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 8 15 8
        132 2 25 25 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1013 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 15 8 8
        0 0 15 8 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1020 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1013 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0515_0572 :
    rowColumnCheck integerGrams directData pair0515 572 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair0572
    572 pair_query0572.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair0572
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair0572
      8 15 9 14 0
      0 0 0 0
      pair_query0515.permutations pair_query0572.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair0572
        515 572 132 2 10 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query0572
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 14 15
        8 1 2 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query0953
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 9 15
        140 2 20 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0550 ordered_query0618
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 9 14 8
        140 2 27 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1014 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 14 9 8
        8 1 33 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1019 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1332 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0515_0628 :
    rowColumnCheck integerGrams directData pair0515 628 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair0628
    628 pair_query0628.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair0628
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair0628
      8 15 10 13 0
      0 0 0 0
      pair_query0515.permutations pair_query0628.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair0628
        515 628 132 2 10 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query0628
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 13 15
        136 1 2 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query0886
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 10 15
        12 2 20 22 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0549 ordered_query0685
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 10 13 8
        12 2 27 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1015 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 13 10 8
        136 1 33 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1018 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1332 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0515_0683 :
    rowColumnCheck integerGrams directData pair0515 683 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair0683
    683 pair_query0683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair0683
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair0683
      8 15 11 12 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query0515.permutations pair_query0683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair0683
        515 683 132 2 10 11 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query0683
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 12 15
        128 1 2 3 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query0819
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 11 15
        4 1 20 23 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0548 ordered_query0752
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0823 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 11 12 8
        4 1 33 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1016 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 12 11 8
        128 1 13 12 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1017 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0532 (by decide +kernel))
  · exact scalar047_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
