/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch004
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch004.coefficient_0327_2070
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Entries058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0327_2070 :
    rowColumnCheck integerGrams directData pair0327 2070 = true := by
  apply row_decoded_column integerGrams directData pair0327 pair2070
    2070 pair_query2070.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair2070
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0327 pair2070
      5 7 47 49 0
      0 0 0 0
      pair_query0327.permutations pair_query2070.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0327 pair2070
        327 2070 136 1 11 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0327 pair_query2070
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 47 49 7
        29 3 2 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0382 ordered_query3290
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 49 47 7
        149 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0384 ordered_query3156
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 47 49 5
        149 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0516 ordered_query3288
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 49 47 5
        29 3 4 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0518 ordered_query3154
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0327_2090 :
    rowColumnCheck integerGrams directData pair0327 2090 = true := by
  apply row_decoded_column integerGrams directData pair0327 pair2090
    2090 pair_query2090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair2090
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0327 pair2090
      5 7 48 50 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0327.permutations pair_query2090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0327 pair2090
        327 2090 136 1 11 18 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0327 pair_query2090
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 48 50 7
        21 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0383 ordered_query3357
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 50 48 7
        157 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0385 ordered_query3223
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 48 50 5
        157 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0517 ordered_query3355
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 50 48 5
        21 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0519 ordered_query3221
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0327_2225 :
    rowColumnCheck integerGrams directData pair0327 2225 = true := by
  apply row_decoded_column integerGrams directData pair0327 pair2225
    2225 pair_query2225.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair2225
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0327 pair2225
      5 7 57 59 0
      0 0 0 0
      pair_query0327.permutations pair_query2225.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0327 pair2225
        327 2225 136 1 11 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0327 pair_query2225
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 57 59 7
        28 3 2 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0392 ordered_query3960
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 59 57 7
        148 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0394 ordered_query3826
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 57 59 5
        148 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0526 ordered_query3958
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 59 57 5
        28 3 4 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0528 ordered_query3824
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0327_2235 :
    rowColumnCheck integerGrams directData pair0327 2235 = true := by
  apply row_decoded_column integerGrams directData pair0327 pair2235
    2235 pair_query2235.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair2235
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0327 pair2235
      5 7 58 60 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0327.permutations pair_query2235.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0327 pair2235
        327 2235 136 1 11 19 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0327 pair_query2235
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 58 60 7
        20 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0393 ordered_query4027
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 60 58 7
        156 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0395 ordered_query3893
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 58 60 5
        156 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0527 ordered_query4025
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 60 58 5
        20 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0529 ordered_query3891
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0328_0013 :
    rowColumnCheck integerGrams directData pair0328 13 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair0013
    13 pair_query0013.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair0013
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair0013
      5 8 0 13 0
      0 0 0 0
      pair_query0328.permutations pair_query0013.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair0013
        328 13 72 2 10 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query0013
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 0 13 8
        12 2 17 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0335 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 13 0 8
        68 1 21 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0348 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0840 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 13 5
        68 1 10 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0536 ordered_query0876
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0431 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 0 5
        12 2 20 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0549 ordered_query0005
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0328_0078 :
    rowColumnCheck integerGrams directData pair0328 78 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair0078
    78 pair_query0078.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair0078
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair0078
      5 8 1 12 0
      0 0 0 0
      pair_query0328.permutations pair_query0078.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair0078
        328 78 72 2 10 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query0078
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 1 12 8
        4 1 11 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0336 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0470 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 12 1 8
        76 2 21 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0347 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 12 5
        76 2 10 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0537 ordered_query0809
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 1 5
        4 1 20 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0548 ordered_query0072
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0801 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0328_0146 :
    rowColumnCheck integerGrams directData pair0328 146 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair0146
    146 pair_query0146.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair0146
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair0146
      5 8 2 15 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query0328.permutations pair_query0146.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair0146
        328 146 72 2 10 8 14
        (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query0146
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 2 15 8
        132 2 19 25 28
        (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query0337 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 15 2 8
        204 2 22 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0350 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 15 5
        204 2 10 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0538 ordered_query1010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 2 5
        132 2 20 8 28
        1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0551 ordered_query0139
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_0328_0209 :
    rowColumnCheck integerGrams directData pair0328 209 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair0209
    209 pair_query0209.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair0209
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair0209
      5 8 3 14 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query0328.permutations pair_query0209.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair0209
        328 209 72 2 10 9 14
        (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query0209
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 3 14 8
        140 2 18 25 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query0338 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 14 3 8
        196 2 23 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0349 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0645 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 14 5
        196 2 10 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0539 ordered_query0943
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 3 5
        140 2 20 9 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0550 ordered_query0206
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_0328_0267 :
    rowColumnCheck integerGrams directData pair0328 267 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair0267
    267 pair_query0267.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair0267
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair0267
      5 8 4 9 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query0328.permutations pair_query0267.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair0267
        328 267 72 2 10 11 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query0267
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 9 8
        8 1 11 12 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query0339 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0452 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 9 4 8
        64 1 31 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0344 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 9 5
        64 1 20 21 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0540 ordered_query0608
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0821 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 4 5
        8 1 2 1 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0081 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_0328_0328 :
    rowColumnCheck integerGrams directData pair0328 328 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair0328
    328 pair_query0328.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair0328
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair0328
      5 8 5 8 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query0328.permutations pair_query0328.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair0328
        328 328 72 2 10 10 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query0328
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 8 8
        0 0 5 8 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0340 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 8 5 8
        72 2 25 25 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query0343 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 8 5
        72 2 20 20 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0541 ordered_query0541
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 5 5
        0 0 8 5 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0541 (by decide +kernel))
  · exact scalar056_14

theorem coefficient_0328_0392 :
    rowColumnCheck integerGrams directData pair0328 392 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair0392
    392 pair_query0392.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair0392
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair0392
      5 8 6 11 0
      0 0 0 0
      pair_query0328.permutations pair_query0392.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair0392
        328 392 72 2 10 13 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query0392
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 11 8
        128 1 31 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0341 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 11 6 8
        200 2 26 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0346 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 11 5
        200 2 20 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0542 ordered_query0742
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 6 5
        128 1 2 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0328_0451 :
    rowColumnCheck integerGrams directData pair0328 451 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair0451
    451 pair_query0451.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair0451
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair0451
      5 8 7 10 0
      0 0 0 0
      pair_query0328.permutations pair_query0451.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair0451
        328 451 72 2 10 12 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query0451
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 10 8
        136 1 21 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0342 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0852 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 10 7 8
        192 2 27 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0345 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 10 5
        192 2 20 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0543 ordered_query0675
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 7 5
        136 1 2 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0111 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0328_1008 :
    rowColumnCheck integerGrams directData pair0328 1008 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair1008
    1008 pair_query1008.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair1008
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair1008
      5 8 17 22 0
      0 0 0 0
      pair_query0328.permutations pair_query1008.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair1008
        328 1008 72 2 10 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query1008
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 17 22 8
        6 2 2 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0352 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 22 17 8
        78 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0357 ordered_query1147
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 17 22 5
        78 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0553 ordered_query1479
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 17 5
        6 2 8 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0558 ordered_query1144
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0328_1337 :
    rowColumnCheck integerGrams directData pair0328 1337 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair1337
    1337 pair_query1337.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair1337
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair1337
      5 8 24 29 0
      0 0 0 0
      pair_query0328.permutations pair_query1337.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair1337
        328 1337 72 2 10 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query1337
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 24 29 8
        38 2 2 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0359 ordered_query1951
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 29 24 8
        110 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0364 ordered_query1616
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 24 29 5
        110 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0560 ordered_query1948
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 29 24 5
        38 2 8 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0565 ordered_query1613
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0328_1617 :
    rowColumnCheck integerGrams directData pair0328 1617 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair1617
    1617 pair_query1617.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair1617
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair1617
      5 8 31 36 0
      0 0 0 0
      pair_query0328.permutations pair_query1617.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair1617
        328 1617 72 2 10 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query1617
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 31 36 8
        36 2 2 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0366 ordered_query2420
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 36 31 8
        108 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0371 ordered_query2085
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 31 36 5
        108 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0567 ordered_query2417
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 36 31 5
        36 2 8 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0572 ordered_query2082
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0328_1848 :
    rowColumnCheck integerGrams directData pair0328 1848 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair1848
    1848 pair_query1848.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair1848
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair1848
      5 8 38 43 0
      0 0 0 0
      pair_query0328.permutations pair_query1848.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair1848
        328 1848 72 2 10 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query1848
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 38 43 8
        5 2 2 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0373 ordered_query2889
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 43 38 8
        77 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0378 ordered_query2554
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 38 43 5
        77 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0574 ordered_query2886
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 43 38 5
        5 2 8 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0579 ordered_query2551
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0328_2093 :
    rowColumnCheck integerGrams directData pair0328 2093 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair2093
    2093 pair_query2093.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair2093
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair2093
      5 8 48 53 0
      0 0 0 0
      pair_query0328.permutations pair_query2093.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair2093
        328 2093 72 2 10 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query2093
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 48 53 8
        21 2 2 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0383 ordered_query3559
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 53 48 8
        93 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0388 ordered_query3224
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 48 53 5
        93 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0584 ordered_query3556
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 53 48 5
        21 2 8 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0589 ordered_query3221
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0328_2238 :
    rowColumnCheck integerGrams directData pair0328 2238 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair2238
    2238 pair_query2238.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair2238
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair2238
      5 8 58 63 0
      0 0 0 0
      pair_query0328.permutations pair_query2238.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair2238
        328 2238 72 2 10 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query2238
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 58 63 8
        20 2 2 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0393 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 63 58 8
        92 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0398 ordered_query3894
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 58 63 5
        92 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0594 ordered_query4226
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 58 5
        20 2 8 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0599 ordered_query3891
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0329_0012 :
    rowColumnCheck integerGrams directData pair0329 12 = true := by
  apply row_decoded_column integerGrams directData pair0329 pair0012
    12 pair_query0012.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair0012
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0329 pair0012
      5 9 0 12 0
      0 0 0 0
      pair_query0329.permutations pair_query0012.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0329 pair0012
        329 12 64 1 11 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0329 pair_query0012
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 0 12 9
        12 2 17 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0335 ordered_query0813
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 12 0 9
        76 2 21 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0347 ordered_query0009
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0588 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 0 12 5
        76 2 17 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0603 ordered_query0809
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 12 0 5
        12 2 21 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0615 ordered_query0005
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0588 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
