/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First010/Proofs/ColumnBatches/Batch028
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First010/Proofs/ColumnBatches/Batch028.coefficient_0674_1939
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.MapsAndSupport042
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0674_1939 :
    rowColumnCheck integerGrams directData pair0674 1939 = true := by
  apply row_decoded_column integerGrams directData pair0674 pair1939
    1939 pair_query1939.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0674 pair1939
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0674 pair1939
      10 59 41 53 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0674.permutations pair_query1939.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0674 pair1939
        674 1939 84 2 3 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0674 pair_query1939
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 41 53 59
        201 3 5 15 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0711 ordered_query3610
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 53 41 59
        157 3 5 15 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0723 ordered_query2806
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 41 53 10
        157 3 16 13 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3994 ordered_query3561
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 53 41 10
        201 3 16 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4006 ordered_query2757
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0301 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0674_1958 :
    rowColumnCheck integerGrams directData pair0674 1958 = true := by
  apply row_decoded_column integerGrams directData pair0674 pair1958
    1958 pair_query1958.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0674 pair1958
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0674 pair1958
      10 59 42 47 0
      0 0 0 0
      pair_query0674.permutations pair_query1958.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0674 pair1958
        674 1958 84 2 3 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0674 pair_query1958
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 42 47 59
        137 2 3 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0712 ordered_query3208
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 47 42 59
        221 3 2 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0717 ordered_query2873
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 42 47 10
        221 3 16 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3995 ordered_query3159
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 47 42 10
        137 2 25 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4000 ordered_query2824
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0712 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0674_1986 :
    rowColumnCheck integerGrams directData pair0674 1986 = true := by
  apply row_decoded_column integerGrams directData pair0674 pair1986
    1986 pair_query1986.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0674 pair1986
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0674 pair1986
      10 59 43 51 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0674.permutations pair_query1986.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0674 pair1986
        674 1986 84 2 3 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0674 pair_query1986
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 43 51 59
        141 3 5 15 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0713 ordered_query3476
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 51 43 59
        217 3 5 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0721 ordered_query2940
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 43 51 10
        217 3 16 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3996 ordered_query3427
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 51 43 10
        141 3 16 13 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4004 ordered_query2891
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0301 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0675_0128 :
    rowColumnCheck integerGrams directData pair0675 128 = true := by
  apply row_decoded_column integerGrams directData pair0675 pair0128
    128 pair_query0128.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0675 pair0128
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0675 pair0128
      10 60 1 62 0
      0 0 0 0
      pair_query0675.permutations pair_query0128.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0675 pair0128
        675 128 92 3 3 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0675 pair_query0128
        holo_map092 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 1 62 60
        196 2 18 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0671 ordered_query4214
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0520 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 62 1 60
        152 2 3 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0732 ordered_query0127
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 1 62 10
        152 2 19 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4021 ordered_query4164
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0544 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 62 1 10
        196 2 7 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4082 ordered_query0077
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0205 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0675_0383 :
    rowColumnCheck integerGrams directData pair0675 383 = true := by
  apply row_decoded_column integerGrams directData pair0675 pair0383
    383 pair_query0383.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0675 pair0383
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0675 pair0383
      10 60 5 63 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0675.permutations pair_query0383.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0675 pair0383
        675 383 92 3 3 5 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0675 pair_query0383
        holo_map092 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 5 63 60
        192 2 22 16 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0675 ordered_query4281
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0632 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 63 5 60
        156 3 5 3 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0733 ordered_query0395
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 5 63 10
        156 3 10 13 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4025 ordered_query4231
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 63 5 10
        192 2 7 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4083 ordered_query0345
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0223 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0675_0558 :
    rowColumnCheck integerGrams directData pair0675 558 = true := by
  apply row_decoded_column integerGrams directData pair0675 pair0558
    558 pair_query0558.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0675 pair0558
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0675 pair0558
      10 60 8 58 0
      0 0 0 0
      pair_query0675.permutations pair_query0558.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0675 pair0558
        675 558 92 3 3 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0675 pair_query0558
        holo_map092 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 8 58 60
        136 1 12 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0678 ordered_query3946
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 58 8 60
        212 3 3 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0728 ordered_query0596
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 8 58 10
        212 3 8 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4028 ordered_query3896
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 58 8 10
        136 1 39 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4078 ordered_query0546
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1562 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0675_0615 :
    rowColumnCheck integerGrams directData pair0675 615 = true := by
  apply row_decoded_column integerGrams directData pair0675 pair0615
    615 pair_query0615.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0675 pair0615
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0675 pair0615
      10 60 9 57 0
      0 0 0 0
      pair_query0675.permutations pair_query0615.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0675 pair0615
        675 615 92 3 3 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0675 pair_query0615
        holo_map092 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 9 57 60
        128 1 22 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0679 ordered_query3879
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0889 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 57 9 60
        220 3 2 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0727 ordered_query0663
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 9 57 10
        220 3 10 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4029 ordered_query3829
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 57 9 10
        128 1 19 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4077 ordered_query0613
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0792 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0675_0675 :
    rowColumnCheck integerGrams directData pair0675 675 = true := by
  apply row_decoded_column integerGrams directData pair0675 pair0675
    675 pair_query0675.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0675 pair0675
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0675 pair0675
      10 60 10 60 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0675.permutations pair_query0675.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0675 pair0675
        675 675 92 3 3 3 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0675 pair_query0675
        holo_map092 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 10 60 60
        0 0 10 60 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0680 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0730 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 60 10 60
        92 3 3 3 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0730 ordered_query0730
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 10 60 10
        92 3 10 10 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4030 ordered_query4030
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 10 10
        0 0 60 10 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4080 ordered_query0680
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4030 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0675_0730 :
    rowColumnCheck integerGrams directData pair0675 730 = true := by
  apply row_decoded_column integerGrams directData pair0675 pair0730
    730 pair_query0730.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0675 pair0730
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0675 pair0730
      10 60 11 59 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0675.permutations pair_query0730.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0675 pair0730
        675 730 92 3 3 4 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0675 pair_query0730
        holo_map092 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 11 59 60
        8 1 22 29 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0681 ordered_query4013
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0909 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 59 11 60
        84 2 3 4 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0729 ordered_query0797
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 11 59 10
        84 2 13 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4031 ordered_query3963
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0376 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 59 11 10
        8 1 39 32 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4079 ordered_query0747
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1592 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0675_0841 :
    rowColumnCheck integerGrams directData pair0675 841 = true := by
  apply row_decoded_column integerGrams directData pair0675 pair0841
    841 pair_query0841.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0675 pair0841
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0675 pair0841
      10 60 13 61 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0675.permutations pair_query0841.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0675 pair0841
        675 841 92 3 3 6 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0675 pair_query0841
        holo_map092 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 13 61 60
        132 2 22 16 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0683 ordered_query4147
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0632 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 61 13 60
        216 3 5 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0731 ordered_query0931
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 13 61 10
        216 3 10 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4033 ordered_query4097
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 61 13 10
        132 2 7 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4081 ordered_query0881
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0223 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0675_1857 :
    rowColumnCheck integerGrams directData pair0675 1857 = true := by
  apply row_decoded_column integerGrams directData pair0675 pair1857
    1857 pair_query1857.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0675 pair1857
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0675 pair1857
      10 60 38 52 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0675.permutations pair_query1857.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0675 pair1857
        675 1857 92 3 3 8 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0675 pair_query1857
        holo_map092 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 38 52 60
        197 3 3 15 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0708 ordered_query3544
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 52 38 60
        153 2 3 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0722 ordered_query2606
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 38 52 10
        153 2 27 12 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4058 ordered_query3494
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0768 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 52 38 10
        197 3 16 10 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4072 ordered_query2556
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_0675_1959 :
    rowColumnCheck integerGrams directData pair0675 1959 = true := by
  apply row_decoded_column integerGrams directData pair0675 pair1959
    1959 pair_query1959.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0675 pair1959
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0675 pair1959
      10 60 42 48 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0675.permutations pair_query1959.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0675 pair1959
        675 1959 92 3 3 7 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0675 pair_query1959
        holo_map092 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 42 48 60
        137 2 3 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0712 ordered_query3276
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 48 42 60
        213 3 3 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0718 ordered_query2874
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 42 48 10
        213 3 16 10 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4062 ordered_query3226
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 48 42 10
        137 2 27 12 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4068 ordered_query2824
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0768 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0676_0194 :
    rowColumnCheck integerGrams directData pair0676 194 = true := by
  apply row_decoded_column integerGrams directData pair0676 pair0194
    194 pair_query0194.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0676 pair0194
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0676 pair0194
      10 61 2 63 0
      0 0 0 0
      pair_query0676.permutations pair_query0194.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0676 pair0194
        676 194 216 3 5 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0676 pair_query0194
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 2 63 61
        68 1 12 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0672 ordered_query4282
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0519 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 63 2 61
        156 3 5 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0733 ordered_query0195
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 2 63 10
        156 3 11 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4089 ordered_query4231
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 63 2 10
        68 1 29 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4150 ordered_query0144
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1162 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0676_0443 :
    rowColumnCheck integerGrams directData pair0676 443 = true := by
  apply row_decoded_column integerGrams directData pair0676 pair0443
    443 pair_query0443.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0676 pair0443
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0676 pair0443
      10 61 6 62 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0676.permutations pair_query0443.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0676 pair0443
        676 443 216 3 5 6 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0676 pair_query0443
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 6 62 61
        64 1 22 29 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0676 ordered_query4215
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0909 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 62 6 61
        152 2 3 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0732 ordered_query0463
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 6 62 10
        152 2 11 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4093 ordered_query4164
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 62 6 10
        64 1 39 32 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4149 ordered_query0412
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1592 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0676_0676 :
    rowColumnCheck integerGrams directData pair0676 676 = true := by
  apply row_decoded_column integerGrams directData pair0676 pair0676
    676 pair_query0676.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0676 pair0676
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0676 pair0676
      10 61 10 61 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0676.permutations pair_query0676.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0676 pair0676
        676 676 216 3 5 5 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0676 pair_query0676
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 10 61 61
        0 0 10 61 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0680 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0731 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 61 10 61
        216 3 5 5 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0731 ordered_query0731
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 10 61 10
        216 3 13 13 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4097 ordered_query4097
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 10 10
        0 0 61 10 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4148 ordered_query0680
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4097 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0676_0785 :
    rowColumnCheck integerGrams directData pair0676 785 = true := by
  apply row_decoded_column integerGrams directData pair0676 pair0785
    785 pair_query0785.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0676 pair0785
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0676 pair0785
      10 61 12 59 0
      0 0 0 0
      pair_query0676.permutations pair_query0785.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0676 pair0785
        676 785 216 3 5 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0676 pair_query0785
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 12 59 61
        140 2 21 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0682 ordered_query4014
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 59 12 61
        84 2 3 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0729 ordered_query0865
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 12 59 10
        84 2 18 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4099 ordered_query3963
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0516 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 59 12 10
        140 2 16 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4146 ordered_query0814
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0472 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0676_0840 :
    rowColumnCheck integerGrams directData pair0676 840 = true := by
  apply row_decoded_column integerGrams directData pair0676 pair0840
    840 pair_query0840.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0676 pair0840
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0676 pair0840
      10 61 13 60 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0676.permutations pair_query0840.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0676 pair0840
        676 840 216 3 5 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0676 pair_query0840
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 13 60 61
        132 2 22 7 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0683 ordered_query4081
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0623 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 60 13 61
        92 3 3 6 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0730 ordered_query0932
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 13 60 10
        92 3 12 10 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4100 ordered_query4030
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 60 13 10
        132 2 16 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4147 ordered_query0881
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0475 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0676_0890 :
    rowColumnCheck integerGrams directData pair0676 890 = true := by
  apply row_decoded_column integerGrams directData pair0676 pair0890
    890 pair_query0890.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0676 pair0890
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0676 pair0890
      10 61 14 57 0
      0 0 0 0
      pair_query0676.permutations pair_query0890.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0676 pair0890
        676 890 216 3 5 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0676 pair_query0890
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 14 57 61
        4 1 22 9 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0684 ordered_query3880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0889 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 57 14 61
        220 3 2 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0727 ordered_query0999
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 14 57 10
        220 3 12 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4101 ordered_query3829
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 57 14 10
        4 1 19 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4144 ordered_query0948
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0792 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0676_0943 :
    rowColumnCheck integerGrams directData pair0676 943 = true := by
  apply row_decoded_column integerGrams directData pair0676 pair0943
    943 pair_query0943.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0676 pair0943
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0676 pair0943
      10 61 15 58 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0676.permutations pair_query0943.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0676 pair0943
        676 943 216 3 5 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0676 pair_query0943
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 15 58 61
        12 2 22 7 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0685 ordered_query3947
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0623 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 58 15 61
        212 3 3 6 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0728 ordered_query1066
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 15 58 10
        212 3 12 10 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4102 ordered_query3896
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 58 15 10
        12 2 16 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4145 ordered_query1015
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0475 (by decide +kernel))
  · exact scalar056_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
