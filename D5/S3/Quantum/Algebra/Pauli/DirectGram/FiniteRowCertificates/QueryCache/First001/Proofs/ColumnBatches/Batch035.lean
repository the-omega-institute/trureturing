/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/ColumnBatches/Batch035
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/ColumnBatches/Batch035.coefficient_0114_0309
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Entries001Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Entries001Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Ordered001Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Ordered002Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport064
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0114_0309 :
    rowColumnCheck integerGrams directData pair0114 309 = true := by
  apply row_decoded_column integerGrams directData pair0114 pair0309
    309 pair_query0309.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0114 pair0309
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0114 pair0309
      1 48 4 51 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0114.permutations pair_query0309.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0114 pair0309
        114 309 17 1 1 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0114 pair_query0309
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 4 51 48
        12 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0071 ordered_query3465
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 51 4 48
        29 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0118 ordered_query0316
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 4 51 1
        29 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3220 ordered_query3418
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 51 4 1
        12 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3267 ordered_query0269
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0114_0552 :
    rowColumnCheck integerGrams directData pair0114 552 = true := by
  apply row_decoded_column integerGrams directData pair0114 pair0552
    552 pair_query0552.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0114 pair0552
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0114 pair0552
      1 48 8 52 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0114.permutations pair_query0552.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0114 pair0552
        114 552 17 1 1 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0114 pair_query0552
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 8 52 48
        76 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0075 ordered_query3532
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 52 8 48
        93 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0119 ordered_query0584
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 8 52 1
        93 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3224 ordered_query3485
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 52 8 1
        76 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3268 ordered_query0537
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0114_0779 :
    rowColumnCheck integerGrams directData pair0114 779 = true := by
  apply row_decoded_column integerGrams directData pair0114 pair0779
    779 pair_query0779.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0114 pair0779
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0114 pair0779
      1 48 12 53 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0114.permutations pair_query0779.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0114 pair0779
        114 779 17 1 1 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0114 pair_query0779
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 12 53 48
        72 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0079 ordered_query3599
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 53 12 48
        89 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0120 ordered_query0852
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 12 53 1
        89 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3228 ordered_query3552
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 53 12 1
        72 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3269 ordered_query0805
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0114_0990 :
    rowColumnCheck integerGrams directData pair0114 990 = true := by
  apply row_decoded_column integerGrams directData pair0114 pair0990
    990 pair_query0990.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0114 pair0990
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0114 pair0990
      1 48 16 54 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0114.permutations pair_query0990.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0114 pair0990
        114 990 17 1 1 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0114 pair_query0990
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 16 54 48
        10 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0083 ordered_query3666
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 54 16 48
        27 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0121 ordered_query1120
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 16 54 1
        27 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3232 ordered_query3619
        mixed_map027 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 54 16 1
        10 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3270 ordered_query1073
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0114_1320 :
    rowColumnCheck integerGrams directData pair0114 1320 = true := by
  apply row_decoded_column integerGrams directData pair0114 pair1320
    1320 pair_query1320.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0114 pair1320
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0114 pair1320
      1 48 23 55 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0114.permutations pair_query1320.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0114 pair1320
        114 1320 17 1 1 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0114 pair_query1320
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 23 55 48
        42 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0090 ordered_query3733
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 55 23 48
        59 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0122 ordered_query1589
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 23 55 1
        59 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3239 ordered_query3686
        mixed_map059 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 55 23 1
        42 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3271 ordered_query1542
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0114_1601 :
    rowColumnCheck integerGrams directData pair0114 1601 = true := by
  apply row_decoded_column integerGrams directData pair0114 pair1601
    1601 pair_query1601.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0114 pair1601
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0114 pair1601
      1 48 30 56 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0114.permutations pair_query1601.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0114 pair1601
        114 1601 17 1 1 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0114 pair_query1601
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 30 56 48
        40 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0097 ordered_query3800
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 56 30 48
        57 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0123 ordered_query2058
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 30 56 1
        57 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3246 ordered_query3753
        First066Data.first066_mixed_map057 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 56 30 1
        40 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3272 ordered_query2011
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0114_1833 :
    rowColumnCheck integerGrams directData pair0114 1833 = true := by
  apply row_decoded_column integerGrams directData pair0114 pair1833
    1833 pair_query1833.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0114 pair1833
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0114 pair1833
      1 48 37 57 0
      0 0 0 0
      pair_query0114.permutations pair_query1833.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0114 pair1833
        114 1833 17 1 1 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0114 pair_query1833
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 37 57 48
        9 2 1 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0104 ordered_query3867
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 57 37 48
        24 2 1 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0124 ordered_query2527
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 37 57 1
        24 2 21 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3253 ordered_query3820
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 57 37 1
        9 2 21 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3273 ordered_query2480
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0114_1863 :
    rowColumnCheck integerGrams directData pair0114 1863 = true := by
  apply row_decoded_column integerGrams directData pair0114 pair1863
    1863 pair_query1863.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0114 pair1863
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0114 pair1863
      1 48 38 58 0
      0 0 0 0
      pair_query0114.permutations pair_query1863.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0114 pair1863
        114 1863 17 1 1 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0114 pair_query1863
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 38 58 48
        1 1 1 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0105 ordered_query3934
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 58 38 48
        16 1 1 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0125 ordered_query2594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 38 58 1
        16 1 21 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3254 ordered_query3887
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0851 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 58 38 1
        1 1 21 11 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3274 ordered_query2547
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0851 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0114_1892 :
    rowColumnCheck integerGrams directData pair0114 1892 = true := by
  apply row_decoded_column integerGrams directData pair0114 pair1892
    1892 pair_query1892.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0114 pair1892
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0114 pair1892
      1 48 39 59 0
      0 0 0 0
      pair_query0114.permutations pair_query1892.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0114 pair1892
        114 1892 17 1 1 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0114 pair_query1892
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 39 59 48
        129 2 9 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0106 ordered_query4001
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 59 39 48
        144 2 9 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0126 ordered_query2661
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 39 59 1
        144 2 23 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3255 ordered_query3954
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0662 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 59 39 1
        129 2 23 18 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3275 ordered_query2614
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0662 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0114_1920 :
    rowColumnCheck integerGrams directData pair0114 1920 = true := by
  apply row_decoded_column integerGrams directData pair0114 pair1920
    1920 pair_query1920.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0114 pair1920
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0114 pair1920
      1 48 40 60 0
      0 0 0 0
      pair_query0114.permutations pair_query1920.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0114 pair1920
        114 1920 17 1 1 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0114 pair_query1920
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 40 60 48
        137 2 8 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0107 ordered_query4068
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 60 40 48
        152 2 8 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0127 ordered_query2728
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 40 60 1
        152 2 22 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3256 ordered_query4021
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 60 40 1
        137 2 22 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3276 ordered_query2681
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0114_1947 :
    rowColumnCheck integerGrams directData pair0114 1947 = true := by
  apply row_decoded_column integerGrams directData pair0114 pair1947
    1947 pair_query1947.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0114 pair1947
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0114 pair1947
      1 48 41 61 0
      0 0 0 0
      pair_query0114.permutations pair_query1947.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0114 pair1947
        114 1947 17 1 1 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0114 pair_query1947
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 41 61 48
        13 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0108 ordered_query4135
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 61 41 48
        28 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0128 ordered_query2795
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 41 61 1
        28 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3257 ordered_query4088
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 61 41 1
        13 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3277 ordered_query2748
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0114_1973 :
    rowColumnCheck integerGrams directData pair0114 1973 = true := by
  apply row_decoded_column integerGrams directData pair0114 pair1973
    1973 pair_query1973.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0114 pair1973
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0114 pair1973
      1 48 42 62 0
      0 0 0 0
      pair_query0114.permutations pair_query1973.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0114 pair1973
        114 1973 17 1 1 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0114 pair_query1973
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 42 62 48
        77 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0109 ordered_query4202
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 62 42 48
        92 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0129 ordered_query2862
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 42 62 1
        92 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3258 ordered_query4155
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 62 42 1
        77 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3278 ordered_query2815
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0114_1998 :
    rowColumnCheck integerGrams directData pair0114 1998 = true := by
  apply row_decoded_column integerGrams directData pair0114 pair1998
    1998 pair_query1998.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0114 pair1998
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0114 pair1998
      1 48 43 63 0
      0 0 0 0
      pair_query0114.permutations pair_query1998.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0114 pair1998
        114 1998 17 1 1 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0114 pair_query1998
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 43 63 48
        73 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0110 ordered_query4269
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 63 43 48
        88 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0130 ordered_query2929
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 43 63 1
        88 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3259 ordered_query4222
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 63 43 1
        73 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3279 ordered_query2882
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0114_2022 :
    rowColumnCheck integerGrams directData pair0114 2022 = true := by
  apply row_decoded_column integerGrams directData pair0114 pair2022
    2022 pair_query2022.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0114 pair2022
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0114 pair2022
      1 48 44 64 0
      0 0 0 0
      pair_query0114.permutations pair_query2022.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0114 pair2022
        114 2022 17 1 1 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0114 pair_query2022
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 44 64 48
        11 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0111 ordered_query4336
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 64 44 48
        26 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0131 ordered_query2996
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 44 64 1
        26 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3260 ordered_query4289
        First066Data.first066_mixed_map026 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 64 44 1
        11 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3280 ordered_query2949
        mixed_map011 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0114_2045 :
    rowColumnCheck integerGrams directData pair0114 2045 = true := by
  apply row_decoded_column integerGrams directData pair0114 pair2045
    2045 pair_query2045.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0114 pair2045
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0114 pair2045
      1 48 45 65 0
      0 0 0 0
      pair_query0114.permutations pair_query2045.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0114 pair2045
        114 2045 17 1 1 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0114 pair_query2045
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 45 65 48
        43 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0112 ordered_query4403
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 65 45 48
        58 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0132 ordered_query3063
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 45 65 1
        58 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3261 ordered_query4356
        First066Data.first066_mixed_map058 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 65 45 1
        43 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3281 ordered_query3016
        mixed_map043 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0114_2067 :
    rowColumnCheck integerGrams directData pair0114 2067 = true := by
  apply row_decoded_column integerGrams directData pair0114 pair2067
    2067 pair_query2067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0114 pair2067
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0114 pair2067
      1 48 46 66 0
      0 0 0 0
      pair_query0114.permutations pair_query2067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0114 pair2067
        114 2067 17 1 1 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0114 pair_query2067
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 46 66 48
        41 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0113 ordered_query4470
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 66 46 48
        56 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0133 ordered_query3130
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 46 66 1
        56 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3262 ordered_query4423
        First066Data.first066_mixed_map056 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 66 46 1
        41 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3282 ordered_query3083
        First066Data.first066_mixed_map041 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0115_0050 :
    rowColumnCheck integerGrams directData pair0115 50 = true := by
  apply row_decoded_column integerGrams directData pair0115 pair0050
    50 pair_query0050.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0115 pair0050
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0115 pair0050
      1 49 0 50 0
      0 0 0 0
      pair_query0115.permutations pair_query0050.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0115 pair0050
        115 50 145 2 9 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0115 pair_query0050
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 0 50 49
        8 1 10 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0067 ordered_query3399
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 50 0 49
        153 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0117 ordered_query0049
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 0 50 1
        153 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3283 ordered_query3351
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 50 0 1
        8 1 28 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3333 ordered_query0001
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1120 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0115_0115 :
    rowColumnCheck integerGrams directData pair0115 115 = true := by
  apply row_decoded_column integerGrams directData pair0115 pair0115
    115 pair_query0115.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0115 pair0115
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0115 pair0115
      1 49 1 49 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0115.permutations pair_query0115.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0115 pair0115
        115 115 145 2 9 9 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0115 pair_query0115
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 1 49 49
        0 0 1 49 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0068 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 49 1 49
        145 2 9 9 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0116 ordered_query0116
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 1 49 1
        145 2 18 18 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3284 ordered_query3284
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 1 1
        0 0 49 1 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3332 ordered_query0068
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3284 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0115_0179 :
    rowColumnCheck integerGrams directData pair0115 179 = true := by
  apply row_decoded_column integerGrams directData pair0115 pair0179
    179 pair_query0179.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0115 pair0179
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0115 pair0179
      1 49 2 48 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0115.permutations pair_query0179.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0115 pair0179
        115 179 145 2 9 8 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0115 pair_query0179
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 2 48 49
        128 1 30 38 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0069 ordered_query3265
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 1 48 2 49
        17 1 1 2 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0115 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 48 1
        17 1 12 11 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3285 ordered_query3217
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0491 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 48 2 1
        128 1 28 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3331 ordered_query0135
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1140 (by decide +kernel))
  · exact scalar030_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
