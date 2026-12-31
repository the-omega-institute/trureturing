/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First027/ColumnBatches/Batch003
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First027/ColumnBatches/Batch003.coefficient_1459_2229
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Entries027Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1459_2229 :
    rowColumnCheck integerGrams directData pair1459 2229 = true := by
  apply row_decoded_column integerGrams directData pair1459 pair2229
    2229 pair_query2229.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1459 pair2229
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1459 pair2229
      27 28 57 63 0
      0 0 0 0
      pair_query1459.permutations pair_query2229.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1459 pair2229
        1459 2229 64 1 15 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1459 pair_query2229
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 57 63 28
        54 3 2 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1866 ordered_query4249
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 63 57 28
        118 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1872 ordered_query3847
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 57 63 27
        118 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1933 ordered_query4248
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 63 57 27
        54 3 3 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1939 ordered_query3846
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1459_2258 :
    rowColumnCheck integerGrams directData pair1459 2258 = true := by
  apply row_decoded_column integerGrams directData pair1459 pair2258
    2258 pair_query2258.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1459 pair2258
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1459 pair2258
      27 28 61 62 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1459.permutations pair_query2258.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1459 pair2258
        1459 2258 64 1 15 19 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1459 pair_query2258
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 61 62 28
        50 2 5 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1870 ordered_query4182
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 62 61 28
        114 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1871 ordered_query4115
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 61 62 27
        114 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1937 ordered_query4181
        First066Data.first066_mixed_map114 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 62 61 27
        50 2 6 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1938 ordered_query4114
        First066Data.first066_mixed_map050 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0182 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1460_0008 :
    rowColumnCheck integerGrams directData pair1460 8 = true := by
  apply row_decoded_column integerGrams directData pair1460 pair0008
    8 pair_query0008.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair0008
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1460 pair0008
      27 29 0 8 0
      0 0 0 0
      pair_query1460.permutations pair_query0008.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1460 pair0008
        1460 8 68 1 15 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1460 pair_query0008
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 0 8 29
        38 2 17 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1809 ordered_query0565
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 8 0 29
        98 2 19 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1817 ordered_query0029
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 0 8 27
        98 2 17 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1943 ordered_query0563
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 8 0 27
        38 2 19 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1951 ordered_query0027
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1460_0075 :
    rowColumnCheck integerGrams directData pair1460 75 = true := by
  apply row_decoded_column integerGrams directData pair1460 pair0075
    75 pair_query0075.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair0075
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1460 pair0075
      27 29 1 9 0
      0 0 0 0
      pair_query1460.permutations pair_query0075.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1460 pair0075
        1460 75 68 1 15 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1460 pair_query0075
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 1 9 29
        46 3 11 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1810 ordered_query0632
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 9 1 29
        106 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1818 ordered_query0096
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 1 9 27
        106 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1944 ordered_query0630
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 9 1 27
        46 3 13 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1952 ordered_query0094
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1460_0141 :
    rowColumnCheck integerGrams directData pair1460 141 = true := by
  apply row_decoded_column integerGrams directData pair1460 pair0141
    141 pair_query0141.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair0141
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1460 pair0141
      27 29 2 10 0
      0 0 0 0
      pair_query1460.permutations pair_query0141.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1460 pair0141
        1460 141 68 1 15 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1460 pair_query0141
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 2 10 29
        174 3 11 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1811 ordered_query0699
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 10 2 29
        234 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1819 ordered_query0163
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 2 10 27
        234 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1945 ordered_query0697
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 10 2 27
        174 3 13 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1953 ordered_query0161
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1460_0206 :
    rowColumnCheck integerGrams directData pair1460 206 = true := by
  apply row_decoded_column integerGrams directData pair1460 pair0206
    206 pair_query0206.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair0206
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1460 pair0206
      27 29 3 11 0
      0 0 0 0
      pair_query1460.permutations pair_query0206.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1460 pair0206
        1460 206 68 1 15 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1460 pair_query0206
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 3 11 29
        166 3 11 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1812 ordered_query0766
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 11 3 29
        226 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1820 ordered_query0230
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 3 11 27
        226 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1946 ordered_query0764
        mixed_map226 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 11 3 27
        166 3 13 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1954 ordered_query0228
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1460_0270 :
    rowColumnCheck integerGrams directData pair1460 270 = true := by
  apply row_decoded_column integerGrams directData pair1460 pair0270
    270 pair_query0270.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair0270
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1460 pair0270
      27 29 4 12 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1460.permutations pair_query0270.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1460 pair0270
        1460 270 68 1 15 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1460 pair_query0270
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 4 12 29
        34 1 14 6 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1813 ordered_query0833
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 12 4 29
        102 2 18 8 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1821 ordered_query0297
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 4 12 27
        102 2 19 9 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1947 ordered_query0831
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 12 4 27
        34 1 16 4 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1955 ordered_query0295
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0644 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1460_0333 :
    rowColumnCheck integerGrams directData pair1460 333 = true := by
  apply row_decoded_column integerGrams directData pair1460 pair0333
    333 pair_query0333.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair0333
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1460 pair0333
      27 29 5 13 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1460.permutations pair_query0333.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1460 pair0333
        1460 333 68 1 15 11 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1460 pair_query0333
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 5 13 29
        42 2 11 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1814 ordered_query0900
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 13 5 29
        110 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1822 ordered_query0364
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 5 13 27
        110 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1948 ordered_query0898
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 13 5 27
        42 2 13 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1956 ordered_query0362
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0366 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1460_0395 :
    rowColumnCheck integerGrams directData pair1460 395 = true := by
  apply row_decoded_column integerGrams directData pair1460 pair0395
    395 pair_query0395.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair0395
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1460 pair0395
      27 29 6 14 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1460.permutations pair_query0395.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1460 pair0395
        1460 395 68 1 15 12 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1460 pair_query0395
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 6 14 29
        170 2 11 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1815 ordered_query0967
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 14 6 29
        238 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1823 ordered_query0431
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 6 14 27
        238 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1949 ordered_query0965
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 14 6 27
        170 2 13 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1957 ordered_query0429
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0366 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1460_0456 :
    rowColumnCheck integerGrams directData pair1460 456 = true := by
  apply row_decoded_column integerGrams directData pair1460 pair0456
    456 pair_query0456.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair0456
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1460 pair0456
      27 29 7 15 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1460.permutations pair_query0456.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1460 pair0456
        1460 456 68 1 15 13 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1460 pair_query0456
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 7 15 29
        162 2 11 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1816 ordered_query1034
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 15 7 29
        230 3 12 5 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1824 ordered_query0498
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 7 15 27
        230 3 13 6 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1950 ordered_query1032
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 15 7 27
        162 2 13 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1958 ordered_query0496
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0366 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1460_0957 :
    rowColumnCheck integerGrams directData pair1460 957 = true := by
  apply row_decoded_column integerGrams directData pair1460 pair0957
    957 pair_query0957.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair0957
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1460 pair0957
      27 29 16 21 0
      0 0 0 0
      pair_query1460.permutations pair_query0957.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1460 pair0957
        1460 957 68 1 15 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1460 pair_query0957
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 16 21 29
        36 2 21 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1825 ordered_query1436
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 21 16 29
        96 2 23 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1830 ordered_query1101
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 16 21 27
        96 2 21 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1959 ordered_query1434
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 21 16 27
        36 2 23 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1964 ordered_query1099
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1460_1152 :
    rowColumnCheck integerGrams directData pair1460 1152 = true := by
  apply row_decoded_column integerGrams directData pair1460 pair1152
    1152 pair_query1152.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair1152
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1460 pair1152
      27 29 20 22 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1460.permutations pair_query1152.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1460 pair1152
        1460 1152 68 1 15 14 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1460 pair_query1152
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 20 22 29
        32 1 24 36 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1829 ordered_query1503
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0996 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 22 20 29
        100 2 22 26 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1831 ordered_query1369
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 20 22 27
        100 2 23 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1963 ordered_query1501
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 22 20 27
        32 1 26 34 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1965 ordered_query1367
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1074 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1460_1293 :
    rowColumnCheck integerGrams directData pair1460 1293 = true := by
  apply row_decoded_column integerGrams directData pair1460 pair1293
    1293 pair_query1293.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair1293
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1460 pair1293
      27 29 23 28 0
      0 0 0 0
      pair_query1460.permutations pair_query1293.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1460 pair1293
        1460 1293 68 1 15 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1460 pair_query1293
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 23 28 29
        4 1 15 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1832 ordered_query1905
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 28 23 29
        64 1 35 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1837 ordered_query1570
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1405 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 23 28 27
        64 1 15 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1966 ordered_query1903
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 28 23 27
        4 1 35 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1971 ordered_query1568
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1405 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1460_1460 :
    rowColumnCheck integerGrams directData pair1460 1460 = true := by
  apply row_decoded_column integerGrams directData pair1460 pair1460
    1460 pair_query1460.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair1460
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1460 pair1460
      27 29 27 29 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query1460.permutations pair_query1460.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1460 pair1460
        1460 1460 68 1 15 15 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query1460 pair_query1460
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 27 29 29
        0 0 27 29 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query1836 ordered_query1972
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1838 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 29 27 29
        68 1 25 25 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query1838 ordered_query1838
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 27 29 27
        68 1 35 35 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query1970 ordered_query1970
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 29 27 27
        0 0 29 27 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query1972 ordered_query1836
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1970 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_1460_1580 :
    rowColumnCheck integerGrams directData pair1460 1580 = true := by
  apply row_decoded_column integerGrams directData pair1460 pair1580
    1580 pair_query1580.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair1580
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1460 pair1580
      27 29 30 35 0
      0 0 0 0
      pair_query1460.permutations pair_query1580.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1460 pair1580
        1460 1580 68 1 15 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1460 pair_query1580
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 30 35 29
        6 2 21 26 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1839 ordered_query2374
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 35 30 29
        66 2 23 24 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1844 ordered_query2039
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 30 35 27
        66 2 21 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1973 ordered_query2372
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 35 30 27
        6 2 23 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1978 ordered_query2037
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1460_1719 :
    rowColumnCheck integerGrams directData pair1460 1719 = true := by
  apply row_decoded_column integerGrams directData pair1460 pair1719
    1719 pair_query1719.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair1719
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1460 pair1719
      27 29 34 36 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1460.permutations pair_query1719.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1460 pair1719
        1460 1719 68 1 15 16 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1460 pair_query1719
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 34 36 29
        2 1 24 36 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1843 ordered_query2441
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0996 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 36 34 29
        70 2 22 26 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1845 ordered_query2307
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 34 36 27
        70 2 23 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1977 ordered_query2439
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 36 34 27
        2 1 26 34 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1979 ordered_query2305
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1074 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1460_1818 :
    rowColumnCheck integerGrams directData pair1460 1818 = true := by
  apply row_decoded_column integerGrams directData pair1460 pair1818
    1818 pair_query1818.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair1818
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1460 pair1818
      27 29 37 42 0
      0 0 0 0
      pair_query1460.permutations pair_query1818.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1460 pair1818
        1460 1818 68 1 15 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1460 pair_query1818
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 37 42 29
        39 3 2 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1846 ordered_query2843
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 42 37 29
        99 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1851 ordered_query2508
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 37 42 27
        99 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1980 ordered_query2841
        mixed_map099 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 42 37 27
        39 3 4 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1985 ordered_query2506
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1460_1929 :
    rowColumnCheck integerGrams directData pair1460 1929 = true := by
  apply row_decoded_column integerGrams directData pair1460 pair1929
    1929 pair_query1929.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair1929
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1460 pair1929
      27 29 41 43 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1460.permutations pair_query1929.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1460 pair1929
        1460 1929 68 1 15 17 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1460 pair_query1929
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 41 43 29
        35 2 5 16 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1850 ordered_query2910
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 43 41 29
        103 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1852 ordered_query2776
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 41 43 27
        103 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1984 ordered_query2908
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 43 41 27
        35 2 7 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1986 ordered_query2774
        First066Data.first066_mixed_map035 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0210 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1460_2073 :
    rowColumnCheck integerGrams directData pair1460 2073 = true := by
  apply row_decoded_column integerGrams directData pair1460 pair2073
    2073 pair_query2073.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair2073
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1460 pair2073
      27 29 47 52 0
      0 0 0 0
      pair_query1460.permutations pair_query2073.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1460 pair2073
        1460 2073 68 1 15 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1460 pair_query2073
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 47 52 29
        55 3 2 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1856 ordered_query3513
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 52 47 29
        115 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1861 ordered_query3178
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 47 52 27
        115 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1990 ordered_query3511
        mixed_map115 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 52 47 27
        55 3 4 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1995 ordered_query3176
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1460_2144 :
    rowColumnCheck integerGrams directData pair1460 2144 = true := by
  apply row_decoded_column integerGrams directData pair1460 pair2144
    2144 pair_query2144.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1460 pair2144
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1460 pair2144
      27 29 51 53 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1460.permutations pair_query2144.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1460 pair2144
        1460 2144 68 1 15 18 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1460 pair_query2144
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 51 53 29
        51 2 5 16 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1860 ordered_query3580
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 53 51 29
        119 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1862 ordered_query3446
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 51 53 27
        119 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1994 ordered_query3578
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 53 51 27
        51 2 7 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1996 ordered_query3444
        First066Data.first066_mixed_map051 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0210 (by decide +kernel))
  · exact scalar065_12

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
