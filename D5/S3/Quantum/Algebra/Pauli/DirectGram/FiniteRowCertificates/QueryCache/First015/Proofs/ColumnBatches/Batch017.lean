/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch017
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First015/Proofs/ColumnBatches/Batch017.coefficient_0928_2081
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.MapsAndSupport022
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.MapsAndSupport029
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Pairs036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0928_2081 :
    rowColumnCheck integerGrams directData pair0928 2081 = true := by
  apply row_decoded_column integerGrams directData pair0928 pair2081
    2081 pair_query2081.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair2081
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0928 pair2081
      15 43 47 60 0
      0 0 0 0
      pair_query0928.permutations pair_query2081.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0928 pair2081
        928 2081 129 2 4 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0928 pair_query2081
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 47 60 43
        209 3 2 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1052 ordered_query4063
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 60 47 43
        80 2 4 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1065 ordered_query3192
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 47 60 15
        80 2 25 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2928 ordered_query4035
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0713 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 60 47 15
        209 3 15 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2941 ordered_query3164
        mixed_map209 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0277 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0928_2099 :
    rowColumnCheck integerGrams directData pair0928 2099 = true := by
  apply row_decoded_column integerGrams directData pair0928 pair2099
    2099 pair_query2099.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair2099
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0928 pair2099
      15 43 48 59 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0928.permutations pair_query2099.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0928 pair2099
        928 2099 129 2 4 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0928 pair_query2099
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 48 59 43
        217 3 4 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1053 ordered_query3996
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 59 48 43
        88 3 4 14 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1064 ordered_query3259
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 48 59 15
        88 3 17 9 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2929 ordered_query3968
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 59 48 15
        217 3 15 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2940 ordered_query3231
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0279 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0928_2116 :
    rowColumnCheck integerGrams directData pair0928 2116 = true := by
  apply row_decoded_column integerGrams directData pair0928 pair2116
    2116 pair_query2116.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair2116
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0928 pair2116
      15 43 49 58 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0928.permutations pair_query2116.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0928 pair2116
        928 2116 129 2 4 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0928 pair_query2116
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 49 58 43
        89 3 4 16 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1054 ordered_query3929
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 58 49 43
        216 3 4 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1063 ordered_query3326
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 49 58 15
        216 3 17 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2930 ordered_query3901
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 58 49 15
        89 3 15 9 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2939 ordered_query3298
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0279 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0928_2132 :
    rowColumnCheck integerGrams directData pair0928 2132 = true := by
  apply row_decoded_column integerGrams directData pair0928 pair2132
    2132 pair_query2132.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0928 pair2132
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0928 pair2132
      15 43 50 57 0
      0 0 0 0
      pair_query0928.permutations pair_query2132.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0928 pair2132
        928 2132 129 2 4 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0928 pair_query2132
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 50 57 43
        81 2 4 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1055 ordered_query3862
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 57 50 43
        208 3 2 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1062 ordered_query3393
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 50 57 15
        208 3 17 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2931 ordered_query3834
        mixed_map208 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 57 50 15
        81 2 21 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2938 ordered_query3365
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0601 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0929_0929 :
    rowColumnCheck integerGrams directData pair0929 929 = true := by
  apply row_decoded_column integerGrams directData pair0929 pair0929
    929 pair_query0929.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0929 pair0929
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0929 pair0929
      15 44 15 44 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query0929.permutations pair_query0929.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0929 pair0929
        929 929 195 4 0 0 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query0929 pair_query0929
        holo_map195 holo_dim4 holo_nums4
        entry_holo4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 15 44 44
        0 0 15 44 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1020 ordered_query2992
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 44 15 44
        195 4 0 0 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1049 ordered_query1049
        mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 15 44 15
        195 4 5 5 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query2963 ordered_query2963
        mixed_map195 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 44 15 15
        0 0 44 15 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query2992 ordered_query1020
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2963 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_0929_1126 :
    rowColumnCheck integerGrams directData pair0929 1126 = true := by
  apply row_decoded_column integerGrams directData pair0929 pair1126
    1126 pair_query1126.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0929 pair1126
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0929 pair1126
      15 44 19 43 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0929.permutations pair_query1126.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0929 pair1126
        929 1126 195 4 0 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0929 pair_query1126
        holo_map195 holo_dim4 holo_nums4
        entry_holo4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 19 43 44
        66 2 4 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1024 ordered_query2925
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 43 19 44
        129 2 4 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1048 ordered_query1317
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 19 43 15
        129 2 14 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2967 ordered_query2896
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0405 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 43 19 15
        66 2 14 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2991 ordered_query1288
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0405 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0929_1261 :
    rowColumnCheck integerGrams directData pair0929 1261 = true := by
  apply row_decoded_column integerGrams directData pair0929 pair1261
    1261 pair_query1261.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0929 pair1261
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0929 pair1261
      15 44 22 40 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0929.permutations pair_query1261.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0929 pair1261
        929 1261 195 4 0 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0929 pair_query1261
        holo_map195 holo_dim4 holo_nums4
        entry_holo4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 22 40 44
        130 2 4 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1027 ordered_query2724
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 40 22 44
        65 2 4 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1045 ordered_query1518
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 22 40 15
        65 2 14 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2970 ordered_query2695
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0405 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 40 22 15
        130 2 14 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2988 ordered_query1489
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0405 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0930_0930 :
    rowColumnCheck integerGrams directData pair0930 930 = true := by
  apply row_decoded_column integerGrams directData pair0930 pair0930
    930 pair_query0930.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0930 pair0930
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0930 pair0930
      15 45 15 45 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query0930.permutations pair_query0930.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0930 pair0930
        930 930 227 4 0 0 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query0930 pair_query0930
        holo_map227 holo_dim4 holo_nums4
        entry_holo4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 15 45 45
        0 0 15 45 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1020 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 45 15 45
        227 4 0 0 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1050 ordered_query1050
        mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 15 45 15
        227 4 5 5 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3030 ordered_query3030
        mixed_map227 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 15 15
        0 0 45 15 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query1020
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3030 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_0930_1434 :
    rowColumnCheck integerGrams directData pair0930 1434 = true := by
  apply row_decoded_column integerGrams directData pair0930 pair1434
    1434 pair_query1434.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0930 pair1434
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0930 pair1434
      15 45 26 43 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0930.permutations pair_query1434.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0930 pair1434
        930 1434 227 4 0 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0930 pair_query1434
        holo_map227 holo_dim4 holo_nums4
        entry_holo4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 26 43 45
        98 2 4 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1031 ordered_query2926
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 43 26 45
        129 2 4 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1048 ordered_query1787
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 26 43 15
        129 2 15 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3041 ordered_query2896
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 43 26 15
        98 2 14 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3058 ordered_query1757
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0405 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0930_1548 :
    rowColumnCheck integerGrams directData pair0930 1548 = true := by
  apply row_decoded_column integerGrams directData pair0930 pair1548
    1548 pair_query1548.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0930 pair1548
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0930 pair1548
      15 45 29 40 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0930.permutations pair_query1548.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0930 pair1548
        930 1548 227 4 0 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0930 pair_query1548
        holo_map227 holo_dim4 holo_nums4
        entry_holo4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 29 40 45
        162 2 4 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1034 ordered_query2725
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 40 29 45
        65 2 4 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1045 ordered_query1988
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 29 40 15
        65 2 15 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3044 ordered_query2695
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 40 29 15
        162 2 14 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3055 ordered_query1958
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0405 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0931_0931 :
    rowColumnCheck integerGrams directData pair0931 931 = true := by
  apply row_decoded_column integerGrams directData pair0931 pair0931
    931 pair_query0931.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0931 pair0931
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0931 pair0931
      15 46 15 46 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query0931.permutations pair_query0931.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0931 pair0931
        931 931 225 4 0 0 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query0931 pair_query0931
        holo_map225 holo_dim4 holo_nums4
        entry_holo4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 15 46 46
        0 0 15 46 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1020 ordered_query3128
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 46 15 46
        225 4 0 0 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1051 ordered_query1051
        mixed_map225 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 15 46 15
        225 4 5 5 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3097 ordered_query3097
        mixed_map225 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 46 15 15
        0 0 46 15 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query3128 ordered_query1020
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3097 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_0931_1693 :
    rowColumnCheck integerGrams directData pair0931 1693 = true := by
  apply row_decoded_column integerGrams directData pair0931 pair1693
    1693 pair_query1693.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0931 pair1693
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0931 pair1693
      15 46 33 43 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0931.permutations pair_query1693.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0931 pair1693
        931 1693 225 4 0 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0931 pair_query1693
        holo_map225 holo_dim4 holo_nums4
        entry_holo4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 33 43 46
        96 2 4 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1038 ordered_query2927
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 43 33 46
        129 2 4 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1048 ordered_query2257
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 33 43 15
        129 2 16 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3115 ordered_query2896
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0461 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 43 33 15
        96 2 14 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3125 ordered_query2226
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0405 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0931_1786 :
    rowColumnCheck integerGrams directData pair0931 1786 = true := by
  apply row_decoded_column integerGrams directData pair0931 pair1786
    1786 pair_query1786.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0931 pair1786
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0931 pair1786
      15 46 36 40 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0931.permutations pair_query1786.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0931 pair1786
        931 1786 225 4 0 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0931 pair_query1786
        holo_map225 holo_dim4 holo_nums4
        entry_holo4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 36 40 46
        160 2 4 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1041 ordered_query2726
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 40 36 46
        65 2 4 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1045 ordered_query2458
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 36 40 15
        65 2 16 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3118 ordered_query2695
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0461 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 40 36 15
        160 2 14 13 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3122 ordered_query2427
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0405 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0932_0248 :
    rowColumnCheck integerGrams directData pair0932 248 = true := by
  apply row_decoded_column integerGrams directData pair0932 pair0248
    248 pair_query0248.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0932 pair0248
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0932 pair0248
      15 47 3 53 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0932.permutations pair_query0248.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0932 pair0248
        932 248 209 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0932 pair_query0248
        holo_map209 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 3 53 47
        64 1 13 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1008 ordered_query3598
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 53 3 47
        145 2 4 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1058 ordered_query0248
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 3 53 15
        145 2 10 13 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3152 ordered_query3566
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 53 3 15
        64 1 8 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3202 ordered_query0216
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0323 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0932_0493 :
    rowColumnCheck integerGrams directData pair0932 493 = true := by
  apply row_decoded_column integerGrams directData pair0932 pair0493
    493 pair_query0493.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0932 pair0493
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0932 pair0493
      15 47 7 52 0
      0 0 0 0
      pair_query0932.permutations pair_query0493.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0932 pair0493
        932 493 209 3 2 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0932 pair_query0493
        holo_map209 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 7 52 47
        68 1 33 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1012 ordered_query3531
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1338 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 52 7 47
        149 3 6 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1057 ordered_query0516
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 7 52 15
        149 3 7 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3156 ordered_query3499
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 52 7 15
        68 1 8 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3201 ordered_query0484
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0343 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0932_0722 :
    rowColumnCheck integerGrams directData pair0932 722 = true := by
  apply row_decoded_column integerGrams directData pair0932 pair0722
    722 pair_query0722.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0932 pair0722
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0932 pair0722
      15 47 11 51 0
      0 0 0 0
      pair_query0932.permutations pair_query0722.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0932 pair0722
        932 722 209 3 2 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0932 pair_query0722
        holo_map209 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 11 51 47
        4 1 33 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1016 ordered_query3464
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1338 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 51 11 47
        213 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1056 ordered_query0784
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 11 51 15
        213 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3160 ordered_query3432
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 51 11 15
        4 1 8 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3200 ordered_query0752
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0343 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0932_0776 :
    rowColumnCheck integerGrams directData pair0932 776 = true := by
  apply row_decoded_column integerGrams directData pair0932 pair0776
    776 pair_query0776.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0932 pair0776
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0932 pair0776
      15 47 12 50 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0932.permutations pair_query0776.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0932 pair0776
        932 776 209 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0932 pair_query0776
        holo_map209 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 12 50 47
        128 1 13 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1017 ordered_query3397
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 50 12 47
        81 2 4 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1055 ordered_query0851
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 12 50 15
        81 2 10 13 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3161 ordered_query3365
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 50 12 15
        128 1 8 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3199 ordered_query0819
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0323 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0932_0829 :
    rowColumnCheck integerGrams directData pair0932 829 = true := by
  apply row_decoded_column integerGrams directData pair0932 pair0829
    829 pair_query0829.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0932 pair0829
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0932 pair0829
      15 47 13 49 0
      0 0 0 0
      pair_query0932.permutations pair_query0829.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0932 pair0829
        932 829 209 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0932 pair_query0829
        holo_map209 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 13 49 47
        136 1 33 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1018 ordered_query3330
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1338 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 49 13 47
        89 3 4 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1054 ordered_query0918
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 13 49 15
        89 3 7 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3162 ordered_query3298
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 49 13 15
        136 1 8 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3198 ordered_query0886
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0343 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0932_0881 :
    rowColumnCheck integerGrams directData pair0932 881 = true := by
  apply row_decoded_column integerGrams directData pair0932 pair0881
    881 pair_query0881.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0932 pair0881
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0932 pair0881
      15 47 14 48 0
      0 0 0 0
      pair_query0932.permutations pair_query0881.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0932 pair0881
        932 881 209 3 2 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0932 pair_query0881
        holo_map209 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 14 48 47
        8 1 33 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1019 ordered_query3263
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1338 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 48 14 47
        217 3 4 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1053 ordered_query0985
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 14 48 15
        217 3 7 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3163 ordered_query3231
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 48 14 15
        8 1 8 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3197 ordered_query0953
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0343 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
