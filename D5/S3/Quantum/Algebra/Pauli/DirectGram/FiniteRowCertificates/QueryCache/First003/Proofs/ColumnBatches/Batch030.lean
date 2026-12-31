/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch030
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First003/Proofs/ColumnBatches/Batch030.coefficient_0238_0238
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0238_0238 :
    rowColumnCheck integerGrams directData pair0238 238 = true := by
  apply row_decoded_column integerGrams directData pair0238 pair0238
    238 pair_query0238.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0238 pair0238
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0238 pair0238
      3 43 3 43 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0238.permutations pair_query0238.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0238 pair0238
        238 238 193 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0238 pair_query0238
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 43 43
        0 0 3 43 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query2924
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 43 3 43
        193 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0244 ordered_query0244
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 3 43 3
        193 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2884 ordered_query2884
        mixed_map193 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 43 3 3
        0 0 43 3 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2924 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2884 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0238_0483 :
    rowColumnCheck integerGrams directData pair0238 483 = true := by
  apply row_decoded_column integerGrams directData pair0238 pair0483
    483 pair_query0483.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0238 pair0483
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0238 pair0483
      3 43 7 42 0
      0 0 0 0
      pair_query0238.permutations pair_query0483.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0238 pair0483
        238 483 193 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0238 pair_query0483
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 7 42 43
        4 1 3 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0208 ordered_query2857
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 42 7 43
        197 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0243 ordered_query0512
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 7 42 3
        197 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2888 ordered_query2817
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 42 7 3
        4 1 37 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2923 ordered_query0472
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1493 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0238_0712 :
    rowColumnCheck integerGrams directData pair0238 712 = true := by
  apply row_decoded_column integerGrams directData pair0238 pair0712
    712 pair_query0712.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0238 pair0712
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0238 pair0712
      3 43 11 41 0
      0 0 0 0
      pair_query0238.permutations pair_query0712.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0238 pair0712
        238 712 193 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0238 pair_query0712
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 11 41 43
        68 1 3 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0212 ordered_query2790
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 41 11 43
        133 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0242 ordered_query0780
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 11 41 3
        133 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2892 ordered_query2750
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 41 11 3
        68 1 37 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2922 ordered_query0740
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1493 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0238_0766 :
    rowColumnCheck integerGrams directData pair0238 766 = true := by
  apply row_decoded_column integerGrams directData pair0238 pair0766
    766 pair_query0766.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0238 pair0766
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0238 pair0766
      3 43 12 40 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0238.permutations pair_query0766.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0238 pair0766
        238 766 193 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0238 pair_query0766
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 12 40 43
        192 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0213 ordered_query2723
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 12 43
        1 1 3 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query0847
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 12 40 3
        1 1 16 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2893 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0653 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 40 12 3
        192 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2921 ordered_query0807
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0238_0819 :
    rowColumnCheck integerGrams directData pair0238 819 = true := by
  apply row_decoded_column integerGrams directData pair0238 pair0819
    819 pair_query0819.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0238 pair0819
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0238 pair0819
      3 43 13 39 0
      0 0 0 0
      pair_query0238.permutations pair_query0819.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0238 pair0819
        238 819 193 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0238 pair_query0819
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 13 39 43
        200 2 9 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0214 ordered_query2656
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 39 13 43
        9 2 9 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0240 ordered_query0914
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 13 39 3
        9 2 13 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2894 ordered_query2616
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 39 13 3
        200 2 14 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2920 ordered_query0874
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0238_0871 :
    rowColumnCheck integerGrams directData pair0238 871 = true := by
  apply row_decoded_column integerGrams directData pair0238 pair0871
    871 pair_query0871.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0238 pair0871
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0238 pair0871
      3 43 14 38 0
      0 0 0 0
      pair_query0238.permutations pair_query0871.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0238 pair0871
        238 871 193 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0238 pair_query0871
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 14 38 43
        72 2 9 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0215 ordered_query2589
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 38 14 43
        137 2 9 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0239 ordered_query0981
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 14 38 3
        137 2 13 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2895 ordered_query2549
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 38 14 3
        72 2 14 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2919 ordered_query0941
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0238_0922 :
    rowColumnCheck integerGrams directData pair0238 922 = true := by
  apply row_decoded_column integerGrams directData pair0238 pair0922
    922 pair_query0922.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0238 pair0922
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0238 pair0922
      3 43 15 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0238.permutations pair_query0922.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0238 pair0922
        238 922 193 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0238 pair_query0922
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 15 37 43
        64 1 3 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0216 ordered_query2522
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 37 15 43
        129 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0238 ordered_query1048
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 15 37 3
        129 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2896 ordered_query2482
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 37 15 3
        64 1 17 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2918 ordered_query1008
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0693 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0238_2138 :
    rowColumnCheck integerGrams directData pair0238 2138 = true := by
  apply row_decoded_column integerGrams directData pair0238 pair2138
    2138 pair_query2138.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0238 pair2138
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0238 pair2138
      3 43 50 63 0
      0 0 0 0
      pair_query0238.permutations pair_query2138.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0238 pair2138
        238 2138 193 3 0 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0238 pair_query2138
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 63 43
        17 1 3 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query4264
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 63 50 43
        208 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0264 ordered_query3393
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 50 63 3
        208 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2931 ordered_query4224
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 63 50 3
        17 1 26 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2944 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1053 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0238_2180 :
    rowColumnCheck integerGrams directData pair0238 2180 = true := by
  apply row_decoded_column integerGrams directData pair0238 pair2180
    2180 pair_query2180.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0238 pair2180
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0238 pair2180
      3 43 53 60 0
      0 0 0 0
      pair_query0238.permutations pair_query2180.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0238 pair2180
        238 2180 193 3 0 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0238 pair_query2180
        holo_map193 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 53 60 43
        209 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0254 ordered_query4063
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 53 43
        16 1 3 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query3594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 53 60 3
        16 1 36 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2934 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1453 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 60 53 3
        209 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2941 ordered_query3554
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0239_0239 :
    rowColumnCheck integerGrams directData pair0239 239 = true := by
  apply row_decoded_column integerGrams directData pair0239 pair0239
    239 pair_query0239.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0239 pair0239
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0239 pair0239
      3 44 3 44 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0239.permutations pair_query0239.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0239 pair0239
        239 239 131 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0239 pair_query0239
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 44 44
        0 0 3 44 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query2992
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 44 3 44
        131 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0245 ordered_query0245
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 3 44 3
        131 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2951 ordered_query2951
        mixed_map131 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 44 3 3
        0 0 44 3 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2992 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2951 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0239_0976 :
    rowColumnCheck integerGrams directData pair0239 976 = true := by
  apply row_decoded_column integerGrams directData pair0239 pair0976
    976 pair_query0976.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0239 pair0976
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0239 pair0976
      3 44 16 40 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0239.permutations pair_query0976.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0239 pair0976
        239 976 131 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0239 pair_query0976
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 16 40 44
        130 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0217 ordered_query2724
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 40 16 44
        1 1 3 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0241 ordered_query1116
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 16 40 3
        1 1 17 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2964 ordered_query2683
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0693 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 40 16 3
        130 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2988 ordered_query1075
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0239_1025 :
    rowColumnCheck integerGrams directData pair0239 1025 = true := by
  apply row_decoded_column integerGrams directData pair0239 pair1025
    1025 pair_query1025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0239 pair1025
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0239 pair1025
      3 44 17 39 0
      0 0 0 0
      pair_query0239.permutations pair_query1025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0239 pair1025
        239 1025 131 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0239 pair_query1025
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 17 39 44
        138 2 9 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0218 ordered_query2657
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 39 17 44
        9 2 9 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0240 ordered_query1183
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 17 39 3
        9 2 14 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2965 ordered_query2616
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 39 17 3
        138 2 14 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2987 ordered_query1142
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0239_1073 :
    rowColumnCheck integerGrams directData pair0239 1073 = true := by
  apply row_decoded_column integerGrams directData pair0239 pair1073
    1073 pair_query1073.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0239 pair1073
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0239 pair1073
      3 44 18 38 0
      0 0 0 0
      pair_query0239.permutations pair_query1073.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0239 pair1073
        239 1073 131 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0239 pair_query1073
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 18 38 44
        10 2 9 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0219 ordered_query2590
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 38 18 44
        137 2 9 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0239 ordered_query1250
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 18 38 3
        137 2 14 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2966 ordered_query2549
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 38 18 3
        10 2 14 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2986 ordered_query1209
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0239_1120 :
    rowColumnCheck integerGrams directData pair0239 1120 = true := by
  apply row_decoded_column integerGrams directData pair0239 pair1120
    1120 pair_query1120.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0239 pair1120
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0239 pair1120
      3 44 19 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0239.permutations pair_query1120.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0239 pair1120
        239 1120 131 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0239 pair_query1120
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 19 37 44
        2 1 3 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0220 ordered_query2523
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 37 19 44
        129 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0238 ordered_query1317
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 19 37 3
        129 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2967 ordered_query2482
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 37 19 3
        2 1 17 13 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2985 ordered_query1276
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0693 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0239_1437 :
    rowColumnCheck integerGrams directData pair0239 1437 = true := by
  apply row_decoded_column integerGrams directData pair0239 pair1437
    1437 pair_query1437.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0239 pair1437
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0239 pair1437
      3 44 26 46 0
      0 0 0 0
      pair_query0239.permutations pair_query1437.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0239 pair1437
        239 1437 131 3 0 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0239 pair_query1437
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 26 46 44
        34 1 3 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0227 ordered_query3126
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 46 26 44
        161 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0247 ordered_query1786
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 26 46 3
        161 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2974 ordered_query3085
        First066Data.first066_mixed_map161 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 46 26 3
        34 1 27 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2994 ordered_query1745
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1093 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0239_1695 :
    rowColumnCheck integerGrams directData pair0239 1695 = true := by
  apply row_decoded_column integerGrams directData pair0239 pair1695
    1695 pair_query1695.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0239 pair1695
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0239 pair1695
      3 44 33 45 0
      0 0 0 0
      pair_query0239.permutations pair_query1695.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0239 pair1695
        239 1695 131 3 0 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0239 pair_query1695
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 33 45 44
        32 1 3 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0234 ordered_query3059
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 45 33 44
        163 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0246 ordered_query2255
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 33 45 3
        163 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2981 ordered_query3018
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 45 33 3
        32 1 37 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2993 ordered_query2214
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1493 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0239_2139 :
    rowColumnCheck integerGrams directData pair0239 2139 = true := by
  apply row_decoded_column integerGrams directData pair0239 pair2139
    2139 pair_query2139.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0239 pair2139
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0239 pair2139
      3 44 50 64 0
      0 0 0 0
      pair_query0239.permutations pair_query2139.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0239 pair2139
        239 2139 131 3 0 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0239 pair_query2139
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 50 64 44
        17 1 3 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0251 ordered_query4332
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 64 50 44
        146 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0265 ordered_query3394
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 50 64 3
        146 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2998 ordered_query4291
        First066Data.first066_mixed_map146 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 64 50 3
        17 1 27 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3012 ordered_query3353
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1093 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0239_2193 :
    rowColumnCheck integerGrams directData pair0239 2193 = true := by
  apply row_decoded_column integerGrams directData pair0239 pair2193
    2193 pair_query2193.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0239 pair2193
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0239 pair2193
      3 44 54 60 0
      0 0 0 0
      pair_query0239.permutations pair_query2193.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0239 pair2193
        239 2193 131 3 0 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0239 pair_query2193
        holo_map131 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 54 60 44
        147 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0255 ordered_query4064
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 60 54 44
        16 1 3 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0261 ordered_query3662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 54 60 3
        16 1 37 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3002 ordered_query4023
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1493 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 60 54 3
        147 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3008 ordered_query3621
        mixed_map147 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0240_0240 :
    rowColumnCheck integerGrams directData pair0240 240 = true := by
  apply row_decoded_column integerGrams directData pair0240 pair0240
    240 pair_query0240.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0240 pair0240
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0240 pair0240
      3 45 3 45 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0240.permutations pair_query0240.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0240 pair0240
        240 240 163 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0240 pair_query0240
        holo_map163 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 3 45 45
        0 0 3 45 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0204 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 3 45 3 45
        163 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0246 ordered_query0246
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 3 45 3
        163 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3018 ordered_query3018
        mixed_map163 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 3 3
        0 0 45 3 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3060 ordered_query0204
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3018 (by decide +kernel))
  · exact scalar030_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
