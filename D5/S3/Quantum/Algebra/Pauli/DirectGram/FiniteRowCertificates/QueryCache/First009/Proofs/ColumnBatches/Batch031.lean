/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First009/Proofs/ColumnBatches/Batch031
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First009/Proofs/ColumnBatches/Batch031.coefficient_0621_0127
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.MapsAndSupport021
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.MapsAndSupport028
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Pairs028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Pairs028Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Pairs028Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Pairs035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Pairs035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.MapsAndSupport041
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0621_0127 :
    rowColumnCheck integerGrams directData pair0621 127 = true := by
  apply row_decoded_column integerGrams directData pair0621 pair0127
    127 pair_query0127.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0621 pair0127
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0621 pair0127
      9 63 1 61 0
      0 0 0 0
      pair_query0621.permutations pair_query0127.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0621 pair0127
        621 127 28 3 5 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0621 pair_query0127
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 1 61 63
        68 1 11 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0604 ordered_query4150
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 61 1 63
        88 3 5 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0664 ordered_query0130
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 1 61 9
        88 3 11 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4222 ordered_query4096
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 61 1 9
        68 1 39 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4282 ordered_query0076
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1561 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0621_0316 :
    rowColumnCheck integerGrams directData pair0621 316 = true := by
  apply row_decoded_column integerGrams directData pair0621 pair0316
    316 pair_query0316.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0621 pair0316
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0621 pair0316
      9 63 4 58 0
      0 0 0 0
      pair_query0621.permutations pair_query0316.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0621 pair0316
        621 316 28 3 5 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0621 pair_query0316
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 4 58 63
        72 2 21 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0607 ordered_query3949
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 58 4 63
        84 2 2 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0661 ordered_query0331
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 4 58 9
        84 2 19 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4225 ordered_query3895
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0543 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 58 4 9
        72 2 16 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4279 ordered_query0277
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0472 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0621_0377 :
    rowColumnCheck integerGrams directData pair0621 377 = true := by
  apply row_decoded_column integerGrams directData pair0621 pair0377
    377 pair_query0377.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0621 pair0377
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0621 pair0377
      9 63 5 57 0
      0 0 0 0
      pair_query0621.permutations pair_query0377.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0621 pair0377
        621 377 28 3 5 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0621 pair_query0377
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 5 57 63
        64 1 21 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0608 ordered_query3882
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0849 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 57 5 63
        92 3 2 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0660 ordered_query0398
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 5 57 9
        92 3 13 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4226 ordered_query3828
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 57 5 9
        64 1 19 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4278 ordered_query0344
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0791 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0621_0441 :
    rowColumnCheck integerGrams directData pair0621 441 = true := by
  apply row_decoded_column integerGrams directData pair0621 pair0441
    441 pair_query0441.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0621 pair0441
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0621 pair0441
      9 63 6 60 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0621.permutations pair_query0441.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0621 pair0441
        621 441 28 3 5 3 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0621 pair_query0441
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 6 60 63
        192 2 23 7 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0609 ordered_query4083
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0651 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 60 6 63
        220 3 3 5 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0663 ordered_query0465
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 6 60 9
        220 3 13 10 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4227 ordered_query4029
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 60 6 9
        192 2 16 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4281 ordered_query0411
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0474 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0621_0500 :
    rowColumnCheck integerGrams directData pair0621 500 = true := by
  apply row_decoded_column integerGrams directData pair0621 pair0500
    500 pair_query0500.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0621 pair0500
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0621 pair0500
      9 63 7 59 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0621.permutations pair_query0500.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0621 pair0500
        621 500 28 3 5 4 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0621 pair_query0500
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 7 59 63
        200 2 22 7 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0610 ordered_query4016
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0623 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 59 7 63
        212 3 4 5 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0662 ordered_query0532
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 7 59 9
        212 3 13 9 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4228 ordered_query3962
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 59 7 9
        200 2 16 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4280 ordered_query0478
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0475 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0621_0621 :
    rowColumnCheck integerGrams directData pair0621 621 = true := by
  apply row_decoded_column integerGrams directData pair0621 pair0621
    621 pair_query0621.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0621 pair0621
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0621 pair0621
      9 63 9 63 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0621.permutations pair_query0621.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0621 pair0621
        621 621 28 3 5 5 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0621 pair_query0621
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 9 63 63
        0 0 9 63 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0612 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0666 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 63 9 63
        28 3 5 5 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0666 ordered_query0666
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 9 63 9
        28 3 13 13 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4230 ordered_query4230
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 9 9
        0 0 63 9 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4284 ordered_query0612
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4230 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0621_0842 :
    rowColumnCheck integerGrams directData pair0621 842 = true := by
  apply row_decoded_column integerGrams directData pair0621 pair0842
    842 pair_query0842.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0621 pair0842
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0621 pair0842
      9 63 13 62 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0621.permutations pair_query0842.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0621 pair0842
        621 842 28 3 5 6 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0621 pair_query0842
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 13 62 63
        4 1 21 29 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0616 ordered_query4217
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0869 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 62 13 63
        24 2 3 4 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0665 ordered_query0934
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 13 62 9
        24 2 13 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4234 ordered_query4163
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0376 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 62 13 9
        4 1 39 31 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4283 ordered_query0880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1591 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0621_1856 :
    rowColumnCheck integerGrams directData pair0621 1856 = true := by
  apply row_decoded_column integerGrams directData pair0621 pair1856
    1856 pair_query1856.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0621 pair1856
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0621 pair1856
      9 63 38 51 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0621.permutations pair_query1856.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0621 pair1856
        621 1856 28 3 5 8 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0621 pair_query1856
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 38 51 63
        69 2 2 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0641 ordered_query3480
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 51 38 63
        89 3 5 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0654 ordered_query2609
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 38 51 9
        89 3 17 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4259 ordered_query3426
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 51 38 9
        69 2 27 11 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4272 ordered_query2555
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0767 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0621_1934 :
    rowColumnCheck integerGrams directData pair0621 1934 = true := by
  apply row_decoded_column integerGrams directData pair0621 pair1934
    1934 pair_query1934.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0621 pair1934
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0621 pair1934
      9 63 41 48 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0621.permutations pair_query1934.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0621 pair1934
        621 1934 28 3 5 7 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0621 pair_query1934
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 41 48 63
        73 3 5 14 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0644 ordered_query3279
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 48 41 63
        85 2 2 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0651 ordered_query2810
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 41 48 9
        85 2 27 11 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4262 ordered_query3225
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0767 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 48 41 9
        73 3 17 13 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4269 ordered_query2756
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0319 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_0622_0622 :
    rowColumnCheck integerGrams directData pair0622 622 = true := by
  apply row_decoded_column integerGrams directData pair0622 pair0622
    622 pair_query0622.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0622 pair0622
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0622 pair0622
      9 64 9 64 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query0622.permutations pair_query0622.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0622 pair0622
        622 622 94 4 0 0 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query0622 pair_query0622
        holo_map094 holo_dim4 holo_nums4
        entry_holo4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 9 64 64
        0 0 9 64 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query0612 ordered_query4352
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 64 9 64
        94 4 0 0 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query0667 ordered_query0667
        mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 9 64 9
        94 4 5 5 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query4297 ordered_query4297
        mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 64 9 9
        0 0 64 9 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query4352 ordered_query0612
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4297 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_0622_1048 :
    rowColumnCheck integerGrams directData pair0622 1048 = true := by
  apply row_decoded_column integerGrams directData pair0622 pair1048
    1048 pair_query1048.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0622 pair1048
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0622 pair1048
      9 64 17 62 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0622.permutations pair_query1048.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0622 pair1048
        622 1048 94 4 0 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0622 pair_query1048
        holo_map094 holo_dim4 holo_nums4
        entry_holo4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 17 62 64
        70 2 2 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0620 ordered_query4218
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 62 17 64
        24 2 3 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0665 ordered_query1203
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 17 62 9
        24 2 14 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4305 ordered_query4163
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0404 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 62 17 9
        70 2 16 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4350 ordered_query1148
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0459 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0622_1234 :
    rowColumnCheck integerGrams directData pair0622 1234 = true := by
  apply row_decoded_column integerGrams directData pair0622 pair1234
    1234 pair_query1234.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0622 pair1234
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0622 pair1234
      9 64 21 58 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0622.permutations pair_query1234.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0622 pair1234
        622 1234 94 4 0 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0622 pair_query1234
        holo_map094 holo_dim4 holo_nums4
        entry_holo4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 21 58 64
        10 2 3 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0624 ordered_query3950
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 58 21 64
        84 2 2 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0661 ordered_query1471
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 21 58 9
        84 2 14 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4309 ordered_query3895
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0403 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 58 21 9
        10 2 16 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4346 ordered_query1416
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0460 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0623_0623 :
    rowColumnCheck integerGrams directData pair0623 623 = true := by
  apply row_decoded_column integerGrams directData pair0623 pair0623
    623 pair_query0623.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0623 pair0623
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0623 pair0623
      9 65 9 65 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query0623.permutations pair_query0623.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0623 pair0623
        623 623 126 4 0 0 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query0623 pair_query0623
        holo_map126 holo_dim4 holo_nums4
        entry_holo4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 9 65 65
        0 0 9 65 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query0612 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0668 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 65 9 65
        126 4 0 0 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query0668 ordered_query0668
        mixed_map126 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 9 65 9
        126 4 5 5 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query4364 ordered_query4364
        mixed_map126 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 9 9
        0 0 65 9 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query4420 ordered_query0612
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4364 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_0623_1370 :
    rowColumnCheck integerGrams directData pair0623 1370 = true := by
  apply row_decoded_column integerGrams directData pair0623 pair1370
    1370 pair_query1370.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0623 pair1370
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0623 pair1370
      9 65 24 62 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0623.permutations pair_query1370.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0623 pair1370
        623 1370 126 4 0 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0623 pair_query1370
        holo_map126 holo_dim4 holo_nums4
        entry_holo4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 24 62 65
        102 2 2 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0627 ordered_query4219
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 62 24 65
        24 2 3 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0665 ordered_query1673
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 24 62 9
        24 2 15 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4379 ordered_query4163
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 62 24 9
        102 2 16 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4417 ordered_query1617
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0459 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0623_1528 :
    rowColumnCheck integerGrams directData pair0623 1528 = true := by
  apply row_decoded_column integerGrams directData pair0623 pair1528
    1528 pair_query1528.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0623 pair1528
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0623 pair1528
      9 65 28 58 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0623.permutations pair_query1528.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0623 pair1528
        623 1528 126 4 0 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0623 pair_query1528
        holo_map126 holo_dim4 holo_nums4
        entry_holo4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 28 58 65
        42 2 3 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0631 ordered_query3951
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 58 28 65
        84 2 2 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0661 ordered_query1941
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 28 58 9
        84 2 15 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4383 ordered_query3895
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0431 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 58 28 9
        42 2 16 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4413 ordered_query1885
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0460 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0624_0624 :
    rowColumnCheck integerGrams directData pair0624 624 = true := by
  apply row_decoded_column integerGrams directData pair0624 pair0624
    624 pair_query0624.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0624 pair0624
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0624 pair0624
      9 66 9 66 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query0624.permutations pair_query0624.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0624 pair0624
        624 624 124 4 0 0 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query0624 pair_query0624
        holo_map124 holo_dim4 holo_nums4
        entry_holo4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 9 66 66
        0 0 9 66 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query0612 ordered_query4488
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0669 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 66 9 66
        124 4 0 0 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query0669 ordered_query0669
        First066Data.first066_mixed_map124 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 9 66 9
        124 4 5 5 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query4431 ordered_query4431
        First066Data.first066_mixed_map124 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 66 9 9
        0 0 66 9 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query4488 ordered_query0612
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4431 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_0624_1643 :
    rowColumnCheck integerGrams directData pair0624 1643 = true := by
  apply row_decoded_column integerGrams directData pair0624 pair1643
    1643 pair_query1643.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0624 pair1643
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0624 pair1643
      9 66 31 62 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0624.permutations pair_query1643.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0624 pair1643
        624 1643 124 4 0 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0624 pair_query1643
        holo_map124 holo_dim4 holo_nums4
        entry_holo4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 31 62 66
        100 2 2 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0634 ordered_query4220
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 62 31 66
        24 2 3 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0665 ordered_query2143
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 31 62 9
        24 2 16 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4453 ordered_query4163
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0460 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 62 31 9
        100 2 16 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4484 ordered_query2086
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0459 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0624_1773 :
    rowColumnCheck integerGrams directData pair0624 1773 = true := by
  apply row_decoded_column integerGrams directData pair0624 pair1773
    1773 pair_query1773.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0624 pair1773
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0624 pair1773
      9 66 35 58 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0624.permutations pair_query1773.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0624 pair1773
        624 1773 124 4 0 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0624 pair_query1773
        holo_map124 holo_dim4 holo_nums4
        entry_holo4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 35 58 66
        40 2 3 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0638 ordered_query3952
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 58 35 66
        84 2 2 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0661 ordered_query2411
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 35 58 9
        84 2 16 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4457 ordered_query3895
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0459 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 58 35 9
        40 2 16 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4480 ordered_query2354
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0460 (by decide +kernel))
  · exact scalar036_00

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
