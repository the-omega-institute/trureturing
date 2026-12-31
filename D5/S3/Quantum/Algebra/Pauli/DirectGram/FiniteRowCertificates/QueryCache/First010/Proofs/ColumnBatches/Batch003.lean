/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First010/Proofs/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First010/Proofs/ColumnBatches/Batch003.coefficient_0626_2108
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Entries011Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Entries025Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0626_2108 :
    rowColumnCheck integerGrams directData pair0626 2108 = true := by
  apply row_decoded_column integerGrams directData pair0626 pair2108
    2108 pair_query2108.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0626 pair2108
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0626 pair2108
      10 11 49 50 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0626.permutations pair_query2108.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0626 pair2108
        626 2108 8 1 12 18 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0626 pair_query2108
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 49 50 11
        85 2 3 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0719 ordered_query3361
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 50 49 11
        93 3 3 9 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0720 ordered_query3294
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 49 50 10
        93 3 4 10 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0786 ordered_query3360
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 50 49 10
        85 2 4 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0787 ordered_query3293
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0124 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0626_2224 :
    rowColumnCheck integerGrams directData pair0626 2224 = true := by
  apply row_decoded_column integerGrams directData pair0626 pair2224
    2224 pair_query2224.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0626 pair2224
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0626 pair2224
      10 11 57 58 0
      0 0 0 0
      pair_query0626.permutations pair_query2224.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0626 pair2224
        626 2224 8 1 12 9 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0626 pair_query2224
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 57 58 11
        220 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0727 ordered_query3897
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 58 57 11
        212 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0728 ordered_query3830
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 57 58 10
        212 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0794 ordered_query3896
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 58 57 10
        220 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0795 ordered_query3829
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0626_2243 :
    rowColumnCheck integerGrams directData pair0626 2243 = true := by
  apply row_decoded_column integerGrams directData pair0626 pair2243
    2243 pair_query2243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0626 pair2243
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0626 pair2243
      10 11 59 60 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0626.permutations pair_query2243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0626 pair2243
        626 2243 8 1 12 19 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0626 pair_query2243
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 59 60 11
        84 2 3 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0729 ordered_query4031
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 60 59 11
        92 3 3 9 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0730 ordered_query3964
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 59 60 10
        92 3 4 10 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0796 ordered_query4030
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 60 59 10
        84 2 4 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0797 ordered_query3963
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0124 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0627_0006 :
    rowColumnCheck integerGrams directData pair0627 6 = true := by
  apply row_decoded_column integerGrams directData pair0627 pair0006
    6 pair_query0006.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair0006
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0627 pair0006
      10 12 0 6 0
      0 0 0 0
      pair_query0627.permutations pair_query0006.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0627 pair0006
        627 6 140 2 11 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0627 pair_query0006
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 0 6 12
        204 2 17 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0670 ordered_query0414
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 6 0 12
        64 1 22 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0676 ordered_query0012
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0880 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 0 6 10
        64 1 10 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0804 ordered_query0412
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 6 0 10
        204 2 24 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0810 ordered_query0010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0627_0073 :
    rowColumnCheck integerGrams directData pair0627 73 = true := by
  apply row_decoded_column integerGrams directData pair0627 pair0073
    73 pair_query0073.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair0073
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0627 pair0073
      10 12 1 7 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query0627.permutations pair_query0073.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0627 pair0073
        627 73 140 2 11 8 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0627 pair_query0073
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 1 7 12
        196 2 18 21 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query0671 ordered_query0481
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 7 1 12
        72 2 22 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0677 ordered_query0079
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 1 7 10
        72 2 10 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0805 ordered_query0479
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 7 1 10
        196 2 24 9 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0811 ordered_query0077
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_0627_0135 :
    rowColumnCheck integerGrams directData pair0627 135 = true := by
  apply row_decoded_column integerGrams directData pair0627 pair0135
    135 pair_query0135.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair0135
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0627 pair0135
      10 12 2 4 0
      0 0 0 0
      pair_query0627.permutations pair_query0135.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0627 pair0135
        627 135 140 2 11 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0627 pair_query0135
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 2 4 12
        68 1 12 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0672 ordered_query0280
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 4 2 12
        200 2 21 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0674 ordered_query0146
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 2 4 10
        200 2 10 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0806 ordered_query0278
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 4 2 10
        68 1 30 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0808 ordered_query0144
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1202 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0627_0200 :
    rowColumnCheck integerGrams directData pair0627 200 = true := by
  apply row_decoded_column integerGrams directData pair0627 pair0200
    200 pair_query0200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair0200
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0627 pair0200
      10 12 3 5 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query0627.permutations pair_query0200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0627 pair0200
        627 200 140 2 11 9 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0627 pair_query0200
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 3 5 12
        76 2 18 21 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query0673 ordered_query0347
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 5 3 12
        192 2 22 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0675 ordered_query0213
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 3 5 10
        192 2 10 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0807 ordered_query0345
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 5 3 10
        76 2 24 9 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0809 ordered_query0211
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_0627_0514 :
    rowColumnCheck integerGrams directData pair0627 514 = true := by
  apply row_decoded_column integerGrams directData pair0627 pair0514
    514 pair_query0514.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair0514
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0627 pair0514
      10 12 8 14 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query0627.permutations pair_query0514.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0627 pair0514
        627 514 140 2 11 10 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0627 pair_query0514
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 8 14 12
        136 1 12 13 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query0678 ordered_query0950
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0493 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 14 8 12
        4 1 22 20 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0684 ordered_query0548
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0900 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 8 14 10
        4 1 30 32 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0812 ordered_query0948
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 14 8 10
        136 1 3 2 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0818 ordered_query0546
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0122 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_0627_0573 :
    rowColumnCheck integerGrams directData pair0627 573 = true := by
  apply row_decoded_column integerGrams directData pair0627 pair0573
    573 pair_query0573.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair0573
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0627 pair0573
      10 12 9 15 0
      0 0 0 0
      pair_query0627.permutations pair_query0573.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0627 pair0573
        627 573 140 2 11 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0627 pair_query0573
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 9 15 12
        128 1 22 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0679 ordered_query1017
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0893 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 15 9 12
        12 2 22 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0685 ordered_query0615
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 9 15 10
        12 2 24 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0813 ordered_query1015
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 15 9 10
        128 1 3 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0819 ordered_query0613
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0152 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0627_0627 :
    rowColumnCheck integerGrams directData pair0627 627 = true := by
  apply row_decoded_column integerGrams directData pair0627 pair0627
    627 pair_query0627.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair0627
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0627 pair0627
      10 12 10 12 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query0627.permutations pair_query0627.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0627 pair0627
        627 627 140 2 11 11 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0627 pair_query0627
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 10 12 12
        0 0 10 12 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0680 ordered_query0816
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 12 10 12
        140 2 21 21 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query0682 ordered_query0682
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 10 12 10
        140 2 24 24 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0814 ordered_query0814
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 12 10 10
        0 0 12 10 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0816 ordered_query0680
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0814 (by decide +kernel))
  · exact scalar056_14

theorem coefficient_0627_0684 :
    rowColumnCheck integerGrams directData pair0627 684 = true := by
  apply row_decoded_column integerGrams directData pair0627 pair0684
    684 pair_query0684.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair0684
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0627 pair0684
      10 12 11 13 0
      0 0 0 0
      pair_query0627.permutations pair_query0684.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0627 pair0684
        627 684 140 2 11 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0627 pair_query0684
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 11 13 12
        8 1 22 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0681 ordered_query0883
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0893 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 13 11 12
        132 2 22 21 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0683 ordered_query0749
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 11 13 10
        132 2 24 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0815 ordered_query0881
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 13 11 10
        8 1 3 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0817 ordered_query0747
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0152 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0627_1055 :
    rowColumnCheck integerGrams directData pair0627 1055 = true := by
  apply row_decoded_column integerGrams directData pair0627 pair1055
    1055 pair_query1055.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair1055
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0627 pair1055
      10 12 18 20 0
      0 0 0 0
      pair_query0627.permutations pair_query1055.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0627 pair1055
        627 1055 140 2 11 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0627 pair_query1055
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 18 20 12
        70 2 3 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0688 ordered_query1352
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 20 18 12
        202 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0690 ordered_query1218
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 18 20 10
        202 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0822 ordered_query1350
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 20 18 10
        70 2 9 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0824 ordered_query1216
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0627_1377 :
    rowColumnCheck integerGrams directData pair0627 1377 = true := by
  apply row_decoded_column integerGrams directData pair0627 pair1377
    1377 pair_query1377.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair1377
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0627 pair1377
      10 12 25 27 0
      0 0 0 0
      pair_query0627.permutations pair_query1377.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0627 pair1377
        627 1377 140 2 11 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0627 pair_query1377
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 25 27 12
        102 2 3 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0695 ordered_query1821
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 27 25 12
        234 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0697 ordered_query1687
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 25 27 10
        234 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0829 ordered_query1819
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 27 25 10
        102 2 9 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0831 ordered_query1685
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0627_1650 :
    rowColumnCheck integerGrams directData pair0627 1650 = true := by
  apply row_decoded_column integerGrams directData pair0627 pair1650
    1650 pair_query1650.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair1650
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0627 pair1650
      10 12 32 34 0
      0 0 0 0
      pair_query0627.permutations pair_query1650.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0627 pair1650
        627 1650 140 2 11 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0627 pair_query1650
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 32 34 12
        100 2 3 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0702 ordered_query2290
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 34 32 12
        232 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0704 ordered_query2156
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 32 34 10
        232 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0836 ordered_query2288
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 34 32 10
        100 2 9 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0838 ordered_query2154
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0627_1874 :
    rowColumnCheck integerGrams directData pair0627 1874 = true := by
  apply row_decoded_column integerGrams directData pair0627 pair1874
    1874 pair_query1874.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair1874
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0627 pair1874
      10 12 39 41 0
      0 0 0 0
      pair_query0627.permutations pair_query1874.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0627 pair1874
        627 1874 140 2 11 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0627 pair_query1874
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 39 41 12
        69 2 3 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0709 ordered_query2759
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 41 39 12
        201 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0711 ordered_query2625
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 39 41 10
        201 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0843 ordered_query2757
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 41 39 10
        69 2 9 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0845 ordered_query2623
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0627_2109 :
    rowColumnCheck integerGrams directData pair0627 2109 = true := by
  apply row_decoded_column integerGrams directData pair0627 pair2109
    2109 pair_query2109.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair2109
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0627 pair2109
      10 12 49 51 0
      0 0 0 0
      pair_query0627.permutations pair_query2109.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0627 pair2109
        627 2109 140 2 11 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0627 pair_query2109
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 49 51 12
        85 2 3 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0719 ordered_query3429
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 51 49 12
        217 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0721 ordered_query3295
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 49 51 10
        217 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0853 ordered_query3427
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 51 49 10
        85 2 9 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0855 ordered_query3293
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0627_2244 :
    rowColumnCheck integerGrams directData pair0627 2244 = true := by
  apply row_decoded_column integerGrams directData pair0627 pair2244
    2244 pair_query2244.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0627 pair2244
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0627 pair2244
      10 12 59 61 0
      0 0 0 0
      pair_query0627.permutations pair_query2244.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0627 pair2244
        627 2244 140 2 11 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0627 pair_query2244
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 59 61 12
        84 2 3 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0729 ordered_query4099
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 61 59 12
        216 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0731 ordered_query3965
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 59 61 10
        216 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0863 ordered_query4097
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 61 59 10
        84 2 9 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0865 ordered_query3963
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0628_0007 :
    rowColumnCheck integerGrams directData pair0628 7 = true := by
  apply row_decoded_column integerGrams directData pair0628 pair0007
    7 pair_query0007.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0628 pair0007
    23865452385123749400000000000 0 4
    ((-43959003320686355992444273920) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0628 pair0007
      10 13 0 7 (-43959003320686355992444273920)
      (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520)
      pair_query0628.permutations pair_query0007.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0628 pair0007
        628 7 132 2 12 0 14
        (-1) 1 43959003320686355992444273920 (-43959003320686355992444273920)
        _ _ IntegerQuarticData.holo2 pair_query0628 pair_query0007
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 0 7 13
        204 2 17 23 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query0670 ordered_query0482
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 7 0 13
        72 2 22 0 28
        (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query0677 ordered_query0013
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 0 7 10
        72 2 17 27 28
        1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query0871 ordered_query0479
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 7 0 10
        204 2 26 0 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query0878 ordered_query0010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0728 (by decide +kernel))
  · exact scalar056_10

theorem coefficient_0628_0072 :
    rowColumnCheck integerGrams directData pair0628 72 = true := by
  apply row_decoded_column integerGrams directData pair0628 pair0072
    72 pair_query0072.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0628 pair0072
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0628 pair0072
      10 13 1 6 0
      0 0 0 0
      pair_query0628.permutations pair_query0072.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0628 pair0072
        628 72 132 2 12 9 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0628 pair_query0072
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 1 6 13
        196 2 18 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0671 ordered_query0415
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 6 1 13
        64 1 22 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0676 ordered_query0080
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0881 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 1 6 10
        64 1 11 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0872 ordered_query0412
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0472 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 6 1 10
        196 2 27 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0877 ordered_query0077
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0765 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0628_0136 :
    rowColumnCheck integerGrams directData pair0628 136 = true := by
  apply row_decoded_column integerGrams directData pair0628 pair0136
    136 pair_query0136.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0628 pair0136
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0628 pair0136
      10 13 2 5 0
      0 0 0 0
      pair_query0628.permutations pair_query0136.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0628 pair0136
        628 136 132 2 12 8 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0628 pair_query0136
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 2 5 13
        68 1 12 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0672 ordered_query0348
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 5 2 13
        192 2 22 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0675 ordered_query0147
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0624 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 2 5 10
        192 2 19 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0873 ordered_query0345
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 5 2 10
        68 1 31 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0876 ordered_query0144
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1242 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
