/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First020/ColumnBatches/Batch001.coefficient_1174_0295
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Entries020Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Entries020Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.MapsAndSupport020
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Entries027Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Pairs046Part09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.MapsAndSupport053
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Pairs053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Entries054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Ordered060Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Entries061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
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

theorem coefficient_1174_0295 :
    rowColumnCheck integerGrams directData pair1174 295 = true := by
  apply row_decoded_column integerGrams directData pair1174 pair0295
    295 pair_query0295.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1174 pair0295
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1174 pair0295
      20 44 4 37 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1174.permutations pair_query0295.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1174 pair0295
        1174 295 5 2 5 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1174 pair_query0295
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 37 44
        2 1 14 7 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1344 ordered_query2523
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 37 4 44
        7 3 2 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1377 ordered_query0312
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 4 37 20
        7 3 11 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2952 ordered_query2499
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 37 4 20
        2 1 17 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2985 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0684 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1174_0358 :
    rowColumnCheck integerGrams directData pair1174 358 = true := by
  apply row_decoded_column integerGrams directData pair1174 pair0358
    358 pair_query0358.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1174 pair0358
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1174 pair0358
      20 44 5 38 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1174.permutations pair_query0358.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1174 pair0358
        1174 358 5 2 5 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1174 pair_query0358
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 5 38 44
        10 2 11 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1345 ordered_query2590
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 38 5 44
        15 4 2 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1378 ordered_query0379
        mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 5 38 20
        15 4 5 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2953 ordered_query2566
        mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 38 5 20
        10 2 14 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2986 ordered_query0355
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0394 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1174_0420 :
    rowColumnCheck integerGrams directData pair1174 420 = true := by
  apply row_decoded_column integerGrams directData pair1174 pair0420
    420 pair_query0420.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1174 pair0420
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1174 pair0420
      20 44 6 39 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1174.permutations pair_query0420.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1174 pair0420
        1174 420 5 2 5 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1174 pair_query0420
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 6 39 44
        138 2 11 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1346 ordered_query2657
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 39 6 44
        143 4 2 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1379 ordered_query0446
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 6 39 20
        143 4 5 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2954 ordered_query2633
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 39 6 20
        138 2 14 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2987 ordered_query0422
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0394 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1174_0481 :
    rowColumnCheck integerGrams directData pair1174 481 = true := by
  apply row_decoded_column integerGrams directData pair1174 pair0481
    481 pair_query0481.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1174 pair0481
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1174 pair0481
      20 44 7 40 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1174.permutations pair_query0481.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1174 pair0481
        1174 481 5 2 5 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1174 pair_query0481
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 7 40 44
        130 2 11 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1347 ordered_query2724
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 40 7 44
        135 4 2 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1380 ordered_query0513
        mixed_map135 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 7 40 20
        135 4 5 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2955 ordered_query2700
        mixed_map135 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 40 7 20
        130 2 14 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2988 ordered_query0489
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0394 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1174_0543 :
    rowColumnCheck integerGrams directData pair1174 543 = true := by
  apply row_decoded_column integerGrams directData pair1174 pair0543
    543 pair_query0543.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1174 pair0543
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1174 pair0543
      20 44 8 43 0
      0 0 0 0
      pair_query1174.permutations pair_query0543.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1174 pair0543
        1174 543 5 2 5 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1174 pair_query0543
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 8 43 44
        66 2 19 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1348 ordered_query2925
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0537 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 43 8 44
        71 3 3 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1383 ordered_query0580
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 8 43 20
        71 3 11 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2956 ordered_query2901
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 43 8 20
        66 2 14 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2991 ordered_query0556
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0400 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1174_0768 :
    rowColumnCheck integerGrams directData pair1174 768 = true := by
  apply row_decoded_column integerGrams directData pair1174 pair0768
    768 pair_query0768.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1174 pair0768
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1174 pair0768
      20 44 12 42 0
      0 0 0 0
      pair_query1174.permutations pair_query0768.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1174 pair0768
        1174 768 5 2 5 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1174 pair_query0768
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 12 42 44
        70 2 18 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1352 ordered_query2858
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 42 12 44
        67 3 4 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1382 ordered_query0848
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 12 42 20
        67 3 11 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2960 ordered_query2834
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 42 12 20
        70 2 14 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2990 ordered_query0824
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0401 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1174_1174 :
    rowColumnCheck integerGrams directData pair1174 1174 = true := by
  apply row_decoded_column integerGrams directData pair1174 pair1174
    1174 pair_query1174.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1174 pair1174
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1174 pair1174
      20 44 20 44 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1174.permutations pair_query1174.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1174 pair1174
        1174 1174 5 2 5 5 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1174 pair_query1174
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 44 44
        0 0 20 44 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query2992
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 44 20 44
        5 2 5 5 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1384 ordered_query1384
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 20 44 20
        5 2 14 14 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2968 ordered_query2968
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 44 20 20
        0 0 44 20 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2992 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2968 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1174_1476 :
    rowColumnCheck integerGrams directData pair1174 1476 = true := by
  apply row_decoded_column integerGrams directData pair1174 pair1476
    1476 pair_query1476.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1174 pair1476
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1174 pair1476
      20 44 27 45 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1174.permutations pair_query1476.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1174 pair1476
        1174 1476 5 2 5 6 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1174 pair_query1476
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 45 44
        32 1 34 27 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1367 ordered_query3059
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 45 27 44
        37 3 6 5 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1385 ordered_query1853
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 27 45 20
        37 3 13 12 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2975 ordered_query3035
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 45 27 20
        32 1 37 24 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2993 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1504 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1174_1729 :
    rowColumnCheck integerGrams directData pair1174 1729 = true := by
  apply row_decoded_column integerGrams directData pair1174 pair1729
    1729 pair_query1729.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1174 pair1729
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1174 pair1729
      20 44 34 46 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1174.permutations pair_query1729.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1174 pair1729
        1174 1729 5 2 5 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1174 pair_query1729
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 34 46 44
        34 1 24 37 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1374 ordered_query3126
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0997 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 46 34 44
        39 3 5 6 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1386 ordered_query2322
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 34 46 20
        39 3 12 13 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2982 ordered_query3102
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 46 34 20
        34 1 27 34 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2994 ordered_query2298
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1114 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1174_2082 :
    rowColumnCheck integerGrams directData pair1174 2082 = true := by
  apply row_decoded_column integerGrams directData pair1174 pair2082
    2082 pair_query2082.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1174 pair2082
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1174 pair2082
      20 44 47 61 0
      0 0 0 0
      pair_query1174.permutations pair_query2082.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1174 pair2082
        1174 2082 5 2 5 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1174 pair_query2082
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 47 61 44
        23 3 2 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1387 ordered_query4131
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 61 47 44
        18 2 5 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1401 ordered_query3193
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 47 61 20
        18 2 25 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2995 ordered_query4107
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0714 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 61 47 20
        23 3 15 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3009 ordered_query3169
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0277 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1174_2148 :
    rowColumnCheck integerGrams directData pair1174 2148 = true := by
  apply row_decoded_column integerGrams directData pair1174 pair2148
    2148 pair_query2148.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1174 pair2148
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1174 pair2148
      20 44 51 57 0
      0 0 0 0
      pair_query1174.permutations pair_query2148.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1174 pair2148
        1174 2148 5 2 5 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1174 pair_query2148
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 51 57 44
        19 2 5 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1391 ordered_query3863
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 57 51 44
        22 3 2 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1397 ordered_query3461
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 51 57 20
        22 3 17 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2999 ordered_query3839
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 57 51 20
        19 2 21 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3005 ordered_query3437
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0602 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1174_2169 :
    rowColumnCheck integerGrams directData pair1174 2169 = true := by
  apply row_decoded_column integerGrams directData pair1174 pair2169
    2169 pair_query2169.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1174 pair2169
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1174 pair2169
      20 44 52 63 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1174.permutations pair_query2169.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1174 pair2169
        1174 2169 5 2 5 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1174 pair_query2169
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 52 63 44
        83 3 4 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1392 ordered_query4265
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 63 52 44
        86 3 3 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1403 ordered_query3528
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 52 63 20
        86 3 17 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3000 ordered_query4241
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 63 52 20
        83 3 15 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3011 ordered_query3504
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0279 (by decide +kernel))
  · exact scalar063_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1174_2182 :
    rowColumnCheck integerGrams directData pair1174 2182 = true := by
  apply row_decoded_column integerGrams directData pair1174 pair2182
    2182 pair_query2182.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1174 pair2182
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1174 pair2182
      20 44 53 62 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1174.permutations pair_query2182.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1174 pair2182
        1174 2182 5 2 5 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1174 pair_query2182
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 53 62 44
        87 3 3 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1393 ordered_query4198
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 62 53 44
        82 3 4 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1402 ordered_query3595
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 53 62 20
        82 3 17 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3001 ordered_query4174
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 62 53 20
        87 3 15 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3010 ordered_query3571
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1175_0304 :
    rowColumnCheck integerGrams directData pair1175 304 = true := by
  apply row_decoded_column integerGrams directData pair1175 pair0304
    304 pair_query0304.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1175 pair0304
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1175 pair0304
      20 45 4 46 0
      0 0 0 0
      pair_query1175.permutations pair_query0304.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1175 pair0304
        1175 304 37 3 6 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1175 pair_query0304
        holo_map037 holo_dim3 holo_nums3
        entry_holo3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 46 45
        2 1 14 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1344 ordered_query3127
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0597 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 46 4 45
        39 3 5 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1386 ordered_query0313
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 4 46 20
        39 3 11 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3019 ordered_query3102
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 46 4 20
        2 1 27 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3061 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1084 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1175_1175 :
    rowColumnCheck integerGrams directData pair1175 1175 = true := by
  apply row_decoded_column integerGrams directData pair1175 pair1175
    1175 pair_query1175.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1175 pair1175
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1175 pair1175
      20 45 20 45 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1175.permutations pair_query1175.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1175 pair1175
        1175 1175 37 3 6 6 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1175 pair_query1175
        holo_map037 holo_dim3 holo_nums3
        entry_holo3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 45 45
        0 0 20 45 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 45 20 45
        37 3 6 6 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1385 ordered_query1385
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 20 45 20
        37 3 12 12 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3035 ordered_query3035
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 20 20
        0 0 45 20 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3035 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1175_1475 :
    rowColumnCheck integerGrams directData pair1175 1475 = true := by
  apply row_decoded_column integerGrams directData pair1175 pair1475
    1475 pair_query1475.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1175 pair1475
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1175 pair1475
      20 45 27 44 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1175.permutations pair_query1475.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1175 pair1475
        1175 1475 37 3 6 5 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1175 pair_query1475
        holo_map037 holo_dim3 holo_nums3
        entry_holo3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 44 45
        32 1 34 37 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1367 ordered_query2993
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1397 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 44 27 45
        5 2 5 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1384 ordered_query1854
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 27 44 20
        5 2 15 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3042 ordered_query2968
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 44 27 20
        32 1 27 24 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3059 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1104 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1175_1586 :
    rowColumnCheck integerGrams directData pair1175 1586 = true := by
  apply row_decoded_column integerGrams directData pair1175 pair1586
    1586 pair_query1586.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1175 pair1586
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1175 pair1586
      20 45 30 41 0
      0 0 0 0
      pair_query1175.permutations pair_query1586.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1175 pair1586
        1175 1586 37 3 6 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1175 pair_query1586
        holo_map037 holo_dim3 holo_nums3
        entry_holo3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 30 41 45
        38 2 21 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1370 ordered_query2792
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0593 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 41 30 45
        3 2 5 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1381 ordered_query2055
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 30 41 20
        3 2 18 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3045 ordered_query2767
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 41 30 20
        38 2 14 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3056 ordered_query2030
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0416 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1175_1720 :
    rowColumnCheck integerGrams directData pair1175 1720 = true := by
  apply row_decoded_column integerGrams directData pair1175 pair1720
    1720 pair_query1720.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1175 pair1720
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1175 pair1720
      20 45 34 37 0
      0 0 0 0
      pair_query1175.permutations pair_query1720.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1175 pair1720
        1175 1720 37 3 6 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1175 pair_query1720
        holo_map037 holo_dim3 holo_nums3
        entry_holo3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 34 37 45
        34 1 24 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1374 ordered_query2524
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0967 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 37 34 45
        7 3 2 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1377 ordered_query2323
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 34 37 20
        7 3 12 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3049 ordered_query2499
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 37 34 20
        34 1 17 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3052 ordered_query2298
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0714 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1175_1758 :
    rowColumnCheck integerGrams directData pair1175 1758 = true := by
  apply row_decoded_column integerGrams directData pair1175 pair1758
    1758 pair_query1758.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1175 pair1758
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1175 pair1758
      20 45 35 43 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1175.permutations pair_query1758.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1175 pair1758
        1175 1758 37 3 6 3 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1175 pair_query1758
        holo_map037 holo_dim3 holo_nums3
        entry_holo3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 35 43 45
        98 2 23 5 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1375 ordered_query2926
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0649 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 43 35 45
        71 3 3 6 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1383 ordered_query2390
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 35 43 20
        71 3 12 10 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3050 ordered_query2901
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 43 35 20
        98 2 14 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3058 ordered_query2365
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0418 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1175_1788 :
    rowColumnCheck integerGrams directData pair1175 1788 = true := by
  apply row_decoded_column integerGrams directData pair1175 pair1788
    1788 pair_query1788.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1175 pair1788
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1175 pair1788
      20 45 36 42 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1175.permutations pair_query1788.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1175 pair1788
        1175 1788 37 3 6 4 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1175 pair_query1788
        holo_map037 holo_dim3 holo_nums3
        entry_holo3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 36 42 45
        102 2 22 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1376 ordered_query2859
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0621 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 42 36 45
        67 3 4 6 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1382 ordered_query2457
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 36 42 20
        67 3 12 9 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3051 ordered_query2834
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 42 36 20
        102 2 14 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3057 ordered_query2432
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0419 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1175_2157 :
    rowColumnCheck integerGrams directData pair1175 2157 = true := by
  apply row_decoded_column integerGrams directData pair1175 pair2157
    2157 pair_query2157.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1175 pair2157
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1175 pair2157
      20 45 51 66 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1175.permutations pair_query2157.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1175 pair2157
        1175 2157 37 3 6 7 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1175 pair_query2157
        holo_map037 holo_dim3 holo_nums3
        entry_holo3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 51 66 45
        19 2 5 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1391 ordered_query4467
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 66 51 45
        54 3 5 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1406 ordered_query3462
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 51 66 20
        54 3 17 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3066 ordered_query4442
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 66 51 20
        19 2 22 14 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3081 ordered_query3437
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0630 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1175_2217 :
    rowColumnCheck integerGrams directData pair1175 2217 = true := by
  apply row_decoded_column integerGrams directData pair1175 pair2217
    2217 pair_query2217.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1175 pair2217
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1175 pair2217
      20 45 56 61 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1175.permutations pair_query2217.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1175 pair2217
        1175 2217 37 3 6 8 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1175 pair_query2217
        holo_map037 holo_dim3 holo_nums3
        entry_holo3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 56 61 45
        55 3 5 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1396 ordered_query4132
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 61 56 45
        18 2 5 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1401 ordered_query3797
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 56 61 20
        18 2 26 14 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3071 ordered_query4107
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0742 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 61 56 20
        55 3 15 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3076 ordered_query3772
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0283 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1176_0303 :
    rowColumnCheck integerGrams directData pair1176 303 = true := by
  apply row_decoded_column integerGrams directData pair1176 pair0303
    303 pair_query0303.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1176 pair0303
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1176 pair0303
      20 46 4 45 0
      0 0 0 0
      pair_query1176.permutations pair_query0303.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1176 pair0303
        1176 303 39 3 5 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1176 pair_query0303
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 45 46
        2 1 14 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1344 ordered_query3061
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 45 4 46
        37 3 6 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1385 ordered_query0314
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 4 45 20
        37 3 11 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3086 ordered_query3035
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 45 4 20
        2 1 37 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3127 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1484 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1176_1176 :
    rowColumnCheck integerGrams directData pair1176 1176 = true := by
  apply row_decoded_column integerGrams directData pair1176 pair1176
    1176 pair_query1176.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1176 pair1176
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1176 pair1176
      20 46 20 46 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1176.permutations pair_query1176.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1176 pair1176
        1176 1176 39 3 5 5 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1176 pair_query1176
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 46 46
        0 0 20 46 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query3128
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 46 20 46
        39 3 5 5 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1386 ordered_query1386
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 20 46 20
        39 3 13 13 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3102 ordered_query3102
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 46 20 20
        0 0 46 20 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3128 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3102 (by decide +kernel))
  · exact scalar056_13

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1176_1306 :
    rowColumnCheck integerGrams directData pair1176 1306 = true := by
  apply row_decoded_column integerGrams directData pair1176 pair1306
    1306 pair_query1306.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1176 pair1306
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1176 pair1306
      20 46 23 41 0
      0 0 0 0
      pair_query1176.permutations pair_query1306.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1176 pair1306
        1176 1306 39 3 5 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1176 pair_query1306
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 23 41 46
        36 2 25 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1363 ordered_query2793
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 41 23 46
        3 2 5 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1381 ordered_query1587
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 23 41 20
        3 2 19 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3105 ordered_query2767
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 41 23 20
        36 2 14 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3123 ordered_query1561
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1176_1468 :
    rowColumnCheck integerGrams directData pair1176 1468 = true := by
  apply row_decoded_column integerGrams directData pair1176 pair1468
    1468 pair_query1468.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1176 pair1468
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1176 pair1468
      20 46 27 37 0
      0 0 0 0
      pair_query1176.permutations pair_query1468.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1176 pair1468
        1176 1468 39 3 5 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1176 pair_query1468
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 37 46
        32 1 34 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1367 ordered_query2525
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1367 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 37 27 46
        7 3 2 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1377 ordered_query1855
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 27 37 20
        7 3 13 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3109 ordered_query2499
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 37 27 20
        32 1 17 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3119 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0704 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1176_1513 :
    rowColumnCheck integerGrams directData pair1176 1513 = true := by
  apply row_decoded_column integerGrams directData pair1176 pair1513
    1513 pair_query1513.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1176 pair1513
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1176 pair1513
      20 46 28 43 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1176.permutations pair_query1513.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1176 pair1513
        1176 1513 39 3 5 3 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1176 pair_query1513
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 28 43 46
        96 2 27 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1368 ordered_query2927
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0761 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 43 28 46
        71 3 3 5 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1383 ordered_query1922
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 28 43 20
        71 3 13 10 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3110 ordered_query2901
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 43 28 20
        96 2 14 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3125 ordered_query1896
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0414 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1176_1550 :
    rowColumnCheck integerGrams directData pair1176 1550 = true := by
  apply row_decoded_column integerGrams directData pair1176 pair1550
    1550 pair_query1550.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1176 pair1550
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1176 pair1550
      20 46 29 42 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1176.permutations pair_query1550.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1176 pair1550
        1176 1550 39 3 5 4 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1176 pair_query1550
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 29 42 46
        100 2 26 5 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1369 ordered_query2860
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 42 29 46
        67 3 4 5 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1382 ordered_query1989
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 29 42 20
        67 3 13 9 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3111 ordered_query2834
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 42 29 20
        100 2 14 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3124 ordered_query1963
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1176_1727 :
    rowColumnCheck integerGrams directData pair1176 1727 = true := by
  apply row_decoded_column integerGrams directData pair1176 pair1727
    1727 pair_query1727.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1176 pair1727
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1176 pair1727
      20 46 34 44 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1176.permutations pair_query1727.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1176 pair1727
        1176 1727 39 3 5 6 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1176 pair_query1727
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 34 44 46
        34 1 24 27 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1374 ordered_query2994
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0987 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 44 34 46
        5 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1384 ordered_query2324
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 34 44 20
        5 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3116 ordered_query2968
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 44 34 20
        34 1 37 34 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3126 ordered_query2298
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1514 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1176_2156 :
    rowColumnCheck integerGrams directData pair1176 2156 = true := by
  apply row_decoded_column integerGrams directData pair1176 pair2156
    2156 pair_query2156.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1176 pair2156
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1176 pair2156
      20 46 51 65 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1176.permutations pair_query2156.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1176 pair2156
        1176 2156 39 3 5 7 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1176 pair_query2156
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 51 65 46
        19 2 5 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1391 ordered_query4401
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 65 51 46
        52 3 6 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1405 ordered_query3463
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 51 65 20
        52 3 17 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3133 ordered_query4375
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 65 51 20
        19 2 23 14 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3147 ordered_query3437
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0658 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1176_2206 :
    rowColumnCheck integerGrams directData pair1176 2206 = true := by
  apply row_decoded_column integerGrams directData pair1176 pair2206
    2206 pair_query2206.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1176 pair2206
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1176 pair2206
      20 46 55 61 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1176.permutations pair_query2206.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1176 pair2206
        1176 2206 39 3 5 8 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1176 pair_query2206
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 55 61 46
        53 3 6 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1395 ordered_query4133
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 61 55 46
        18 2 5 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1401 ordered_query3731
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 55 61 20
        18 2 27 14 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3137 ordered_query4107
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0770 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 61 55 20
        53 3 15 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3143 ordered_query3705
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1177_0312 :
    rowColumnCheck integerGrams directData pair1177 312 = true := by
  apply row_decoded_column integerGrams directData pair1177 pair0312
    312 pair_query0312.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1177 pair0312
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1177 pair0312
      20 47 4 54 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1177.permutations pair_query0312.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1177 pair0312
        1177 312 23 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1177 pair_query0312
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 54 47
        2 1 14 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1344 ordered_query3665
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0578 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 54 4 47
        21 2 5 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1394 ordered_query0315
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 4 54 20
        21 2 10 14 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3153 ordered_query3638
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 54 4 20
        2 1 8 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3203 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0324 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1177_0987 :
    rowColumnCheck integerGrams directData pair1177 987 = true := by
  apply row_decoded_column integerGrams directData pair1177 pair0987
    987 pair_query0987.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1177 pair0987
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1177 pair0987
      20 47 16 51 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1177.permutations pair_query0987.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1177 pair0987
        1177 987 23 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1177 pair_query0987
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 16 51 47
        4 1 14 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1356 ordered_query3464
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0578 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 51 16 47
        19 2 5 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1391 ordered_query1119
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 16 51 20
        19 2 10 14 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3165 ordered_query3437
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 51 16 20
        4 1 8 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3200 ordered_query1092
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0324 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1177_1177 :
    rowColumnCheck integerGrams directData pair1177 1177 = true := by
  apply row_decoded_column integerGrams directData pair1177 pair1177
    1177 pair_query1177.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1177 pair1177
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1177 pair1177
      20 47 20 47 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query1177.permutations pair_query1177.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1177 pair1177
        1177 1177 23 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1177 pair_query1177
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 47 47
        0 0 20 47 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1360 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 47 20 47
        23 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1387 ordered_query1387
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 20 47 20
        23 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query3169 ordered_query3169
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 20 20
        0 0 47 20 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3196 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3169 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_1177_1229 :
    rowColumnCheck integerGrams directData pair1177 1229 = true := by
  apply row_decoded_column integerGrams directData pair1177 pair1229
    1229 pair_query1229.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1177 pair1229
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1177 pair1229
      20 47 21 53 0
      0 0 0 0
      pair_query1177.permutations pair_query1229.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1177 pair1229
        1177 1229 23 3 2 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1177 pair_query1229
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 21 53 47
        64 1 34 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1361 ordered_query3598
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 53 21 47
        87 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1393 ordered_query1454
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 21 53 20
        87 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3170 ordered_query3571
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 53 21 20
        64 1 8 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3202 ordered_query1427
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0344 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1177_1273 :
    rowColumnCheck integerGrams directData pair1177 1273 = true := by
  apply row_decoded_column integerGrams directData pair1177 pair1273
    1273 pair_query1273.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1177 pair1273
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1177 pair1273
      20 47 22 52 0
      0 0 0 0
      pair_query1177.permutations pair_query1273.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1177 pair1273
        1177 1273 23 3 2 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1177 pair_query1273
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 22 52 47
        68 1 24 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1362 ordered_query3531
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0978 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 52 22 47
        83 3 4 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1392 ordered_query1521
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 22 52 20
        83 3 7 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3171 ordered_query3504
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 52 22 20
        68 1 8 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3201 ordered_query1494
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0354 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1177_1487 :
    rowColumnCheck integerGrams directData pair1177 1487 = true := by
  apply row_decoded_column integerGrams directData pair1177 pair1487
    1487 pair_query1487.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1177 pair1487
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1177 pair1487
      20 47 27 56 0
      0 0 0 0
      pair_query1177.permutations pair_query1487.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1177 pair1487
        1177 1487 23 3 2 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1177 pair_query1487
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 56 47
        32 1 34 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1367 ordered_query3799
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 56 27 47
        55 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1396 ordered_query1856
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 27 56 20
        55 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3176 ordered_query3772
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 56 27 20
        32 1 8 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3205 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0344 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1177_1738 :
    rowColumnCheck integerGrams directData pair1177 1738 = true := by
  apply row_decoded_column integerGrams directData pair1177 pair1738
    1738 pair_query1738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1177 pair1738
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1177 pair1738
      20 47 34 55 0
      0 0 0 0
      pair_query1177.permutations pair_query1738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1177 pair1738
        1177 1738 23 3 2 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1177 pair_query1738
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 34 55 47
        34 1 24 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1374 ordered_query3732
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0978 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 55 34 47
        53 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1395 ordered_query2325
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 34 55 20
        53 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3183 ordered_query3705
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 55 34 20
        34 1 8 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3204 ordered_query2298
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0354 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1177_1950 :
    rowColumnCheck integerGrams directData pair1177 1950 = true := by
  apply row_decoded_column integerGrams directData pair1177 pair1950
    1950 pair_query1950.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1177 pair1950
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1177 pair1950
      20 47 41 64 0
      0 0 0 0
      pair_query1177.permutations pair_query1950.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1177 pair1950
        1177 1950 23 3 2 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1177 pair_query1950
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 41 64 47
        3 2 5 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1381 ordered_query4335
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 64 41 47
        20 2 5 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1404 ordered_query2794
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 41 64 20
        20 2 20 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3190 ordered_query4308
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 64 41 20
        3 2 20 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3213 ordered_query2767
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0574 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1177_2019 :
    rowColumnCheck integerGrams directData pair1177 2019 = true := by
  apply row_decoded_column integerGrams directData pair1177 pair2019
    2019 pair_query2019.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1177 pair2019
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1177 pair2019
      20 47 44 61 0
      0 0 0 0
      pair_query1177.permutations pair_query2019.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1177 pair2019
        1177 2019 23 3 2 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1177 pair_query2019
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 44 61 47
        5 2 5 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1384 ordered_query4134
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 61 44 47
        18 2 5 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1401 ordered_query2995
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 44 61 20
        18 2 20 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3193 ordered_query4107
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 61 44 20
        5 2 20 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3210 ordered_query2968
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0574 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1178_0374 :
    rowColumnCheck integerGrams directData pair1178 374 = true := by
  apply row_decoded_column integerGrams directData pair1178 pair0374
    374 pair_query0374.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1178 pair0374
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1178 pair0374
      20 48 5 54 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1178.permutations pair_query0374.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1178 pair0374
        1178 374 31 4 2 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1178 pair_query0374
        holo_map031 holo_dim4 holo_nums4
        entry_holo4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 5 54 48
        10 2 11 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1345 ordered_query3666
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 54 5 48
        21 2 5 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1394 ordered_query0383
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 5 54 20
        21 2 11 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3221 ordered_query3638
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 54 5 20
        10 2 6 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3270 ordered_query0355
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0170 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1178_1037 :
    rowColumnCheck integerGrams directData pair1178 1037 = true := by
  apply row_decoded_column integerGrams directData pair1178 pair1037
    1037 pair_query1037.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1178 pair1037
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1178 pair1037
      20 48 17 51 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1178.permutations pair_query1037.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1178 pair1037
        1178 1037 31 4 2 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1178 pair_query1037
        holo_map031 holo_dim4 holo_nums4
        entry_holo4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 17 51 48
        12 2 11 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1357 ordered_query3465
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 51 17 48
        19 2 5 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1391 ordered_query1187
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 17 51 20
        19 2 11 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3233 ordered_query3437
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 51 17 20
        12 2 6 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3267 ordered_query1159
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0170 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1178_1178 :
    rowColumnCheck integerGrams directData pair1178 1178 = true := by
  apply row_decoded_column integerGrams directData pair1178 pair1178
    1178 pair_query1178.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1178 pair1178
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1178 pair1178
      20 48 20 48 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1178.permutations pair_query1178.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1178 pair1178
        1178 1178 31 4 2 2 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1178 pair_query1178
        holo_map031 holo_dim4 holo_nums4
        entry_holo4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 48 48
        0 0 20 48 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query3264
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 48 20 48
        31 4 2 2 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1388 ordered_query1388
        mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 20 48 20
        31 4 3 3 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3236 ordered_query3236
        mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 48 20 20
        0 0 48 20 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query3264 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3236 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1179_0435 :
    rowColumnCheck integerGrams directData pair1179 435 = true := by
  apply row_decoded_column integerGrams directData pair1179 pair0435
    435 pair_query0435.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1179 pair0435
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1179 pair0435
      20 49 6 54 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1179.permutations pair_query0435.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1179 pair0435
        1179 435 159 4 2 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1179 pair_query0435
        holo_map159 holo_dim4 holo_nums4
        entry_holo4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 6 54 49
        138 2 11 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1346 ordered_query3667
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 54 6 49
        21 2 5 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1394 ordered_query0451
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 6 54 20
        21 2 12 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3289 ordered_query3638
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 54 6 20
        138 2 6 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3337 ordered_query0422
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0170 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1179_1086 :
    rowColumnCheck integerGrams directData pair1179 1086 = true := by
  apply row_decoded_column integerGrams directData pair1179 pair1086
    1086 pair_query1086.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1179 pair1086
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1179 pair1086
      20 49 18 51 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1179.permutations pair_query1086.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1179 pair1086
        1179 1086 159 4 2 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1179 pair_query1086
        holo_map159 holo_dim4 holo_nums4
        entry_holo4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 18 51 49
        140 2 11 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1358 ordered_query3466
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 51 18 49
        19 2 5 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1391 ordered_query1255
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 18 51 20
        19 2 12 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3301 ordered_query3437
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 51 18 20
        140 2 6 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3334 ordered_query1226
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0170 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1179_1179 :
    rowColumnCheck integerGrams directData pair1179 1179 = true := by
  apply row_decoded_column integerGrams directData pair1179 pair1179
    1179 pair_query1179.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1179 pair1179
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1179 pair1179
      20 49 20 49 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1179.permutations pair_query1179.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1179 pair1179
        1179 1179 159 4 2 2 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1179 pair_query1179
        holo_map159 holo_dim4 holo_nums4
        entry_holo4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 49 49
        0 0 20 49 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 49 20 49
        159 4 2 2 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1389 ordered_query1389
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 20 49 20
        159 4 3 3 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3303 ordered_query3303
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 20 20
        0 0 49 20 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3303 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1180_0495 :
    rowColumnCheck integerGrams directData pair1180 495 = true := by
  apply row_decoded_column integerGrams directData pair1180 pair0495
    495 pair_query0495.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1180 pair0495
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1180 pair0495
      20 50 7 54 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1180.permutations pair_query0495.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1180 pair0495
        1180 495 151 4 2 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1180 pair_query0495
        holo_map151 holo_dim4 holo_nums4
        entry_holo4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 7 54 50
        130 2 11 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1347 ordered_query3668
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 54 7 50
        21 2 5 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1394 ordered_query0519
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 7 54 20
        21 2 13 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3357 ordered_query3638
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 54 7 20
        130 2 6 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3404 ordered_query0489
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0170 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1180_1134 :
    rowColumnCheck integerGrams directData pair1180 1134 = true := by
  apply row_decoded_column integerGrams directData pair1180 pair1134
    1134 pair_query1134.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1180 pair1134
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1180 pair1134
      20 50 19 51 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1180.permutations pair_query1134.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1180 pair1134
        1180 1134 151 4 2 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1180 pair_query1134
        holo_map151 holo_dim4 holo_nums4
        entry_holo4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 19 51 50
        132 2 11 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1359 ordered_query3467
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 51 19 50
        19 2 5 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1391 ordered_query1323
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 19 51 20
        19 2 13 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3369 ordered_query3437
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 51 19 20
        132 2 6 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3401 ordered_query1293
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0170 (by decide +kernel))
  · exact scalar036_00

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1180_1180 :
    rowColumnCheck integerGrams directData pair1180 1180 = true := by
  apply row_decoded_column integerGrams directData pair1180 pair1180
    1180 pair_query1180.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1180 pair1180
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1180 pair1180
      20 50 20 50 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1180.permutations pair_query1180.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1180 pair1180
        1180 1180 151 4 2 2 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1180 pair_query1180
        holo_map151 holo_dim4 holo_nums4
        entry_holo4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 50 50
        0 0 20 50 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query3400
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 50 20 50
        151 4 2 2 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1390 ordered_query1390
        mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 20 50 20
        151 4 3 3 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3370 ordered_query3370
        mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 50 20 20
        0 0 50 20 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query3400 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3370 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1181_0054 :
    rowColumnCheck integerGrams directData pair1181 54 = true := by
  apply row_decoded_column integerGrams directData pair1181 pair0054
    54 pair_query0054.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair0054
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1181 pair0054
      20 51 0 54 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1181.permutations pair_query0054.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1181 pair0054
        1181 54 19 2 5 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1181 pair_query0054
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 0 54 51
        6 2 17 15 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1340 ordered_query3669
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0491 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 54 0 51
        21 2 5 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1394 ordered_query0051
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 0 54 20
        21 2 17 14 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3417 ordered_query3638
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0490 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 54 0 20
        6 2 6 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3471 ordered_query0020
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0168 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1181_0983 :
    rowColumnCheck integerGrams directData pair1181 983 = true := by
  apply row_decoded_column integerGrams directData pair1181 pair0983
    983 pair_query0983.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair0983
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1181 pair0983
      20 51 16 47 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1181.permutations pair_query0983.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1181 pair0983
        1181 983 19 2 5 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1181 pair_query0983
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 16 47 51
        4 1 14 8 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1356 ordered_query3200
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 47 16 51
        23 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1387 ordered_query1123
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 16 47 20
        23 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3433 ordered_query3169
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 47 16 20
        4 1 18 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3464 ordered_query1092
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0724 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1181_1034 :
    rowColumnCheck integerGrams directData pair1181 1034 = true := by
  apply row_decoded_column integerGrams directData pair1181 pair1034
    1034 pair_query1034.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair1034
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1181 pair1034
      20 51 17 48 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1181.permutations pair_query1034.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1181 pair1034
        1181 1034 19 2 5 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1181 pair_query1034
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 17 48 51
        12 2 11 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1357 ordered_query3267
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 48 17 51
        31 4 2 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1388 ordered_query1190
        mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 17 48 20
        31 4 4 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3434 ordered_query3236
        mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 48 17 20
        12 2 15 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3465 ordered_query1159
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0422 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1181_1084 :
    rowColumnCheck integerGrams directData pair1181 1084 = true := by
  apply row_decoded_column integerGrams directData pair1181 pair1084
    1084 pair_query1084.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair1084
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1181 pair1084
      20 51 18 49 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1181.permutations pair_query1084.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1181 pair1084
        1181 1084 19 2 5 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1181 pair_query1084
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 18 49 51
        140 2 11 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1358 ordered_query3334
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 49 18 51
        159 4 2 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1389 ordered_query1257
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 18 49 20
        159 4 4 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3435 ordered_query3303
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 49 18 20
        140 2 15 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3466 ordered_query1226
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0422 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1181_1133 :
    rowColumnCheck integerGrams directData pair1181 1133 = true := by
  apply row_decoded_column integerGrams directData pair1181 pair1133
    1133 pair_query1133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair1133
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1181 pair1133
      20 51 19 50 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1181.permutations pair_query1133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1181 pair1133
        1181 1133 19 2 5 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1181 pair_query1133
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 19 50 51
        132 2 11 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1359 ordered_query3401
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 50 19 51
        151 4 2 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1390 ordered_query1324
        mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 19 50 20
        151 4 4 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3436 ordered_query3370
        mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 50 19 20
        132 2 15 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3467 ordered_query1293
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0422 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1181_1181 :
    rowColumnCheck integerGrams directData pair1181 1181 = true := by
  apply row_decoded_column integerGrams directData pair1181 pair1181
    1181 pair_query1181.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair1181
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1181 pair1181
      20 51 20 51 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1181.permutations pair_query1181.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1181 pair1181
        1181 1181 19 2 5 5 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1181 pair_query1181
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 51 51
        0 0 20 51 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query3468
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 51 20 51
        19 2 5 5 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1391 ordered_query1391
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 20 51 20
        19 2 14 14 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3437 ordered_query3437
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 51 20 20
        0 0 51 20 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3468 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3437 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1181_1228 :
    rowColumnCheck integerGrams directData pair1181 1228 = true := by
  apply row_decoded_column integerGrams directData pair1181 pair1228
    1228 pair_query1228.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair1228
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1181 pair1228
      20 51 21 52 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1181.permutations pair_query1228.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1181 pair1228
        1181 1228 19 2 5 6 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1181 pair_query1228
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 21 52 51
        64 1 34 28 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1361 ordered_query3535
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 52 21 51
        83 3 4 3 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1392 ordered_query1458
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 21 52 20
        83 3 10 9 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3438 ordered_query3504
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 52 21 20
        64 1 38 24 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3469 ordered_query1427
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1544 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1181_1274 :
    rowColumnCheck integerGrams directData pair1181 1274 = true := by
  apply row_decoded_column integerGrams directData pair1181 pair1274
    1274 pair_query1274.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair1274
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1181 pair1274
      20 51 22 53 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1181.permutations pair_query1274.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1181 pair1274
        1181 1274 19 2 5 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1181 pair_query1274
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 22 53 51
        68 1 24 38 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1362 ordered_query3602
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0998 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 53 22 51
        87 3 3 4 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1393 ordered_query1525
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 22 53 20
        87 3 9 10 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3439 ordered_query3571
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 53 22 20
        68 1 28 34 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3470 ordered_query1494
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1154 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1181_1321 :
    rowColumnCheck integerGrams directData pair1181 1321 = true := by
  apply row_decoded_column integerGrams directData pair1181 pair1321
    1321 pair_query1321.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair1321
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1181 pair1321
      20 51 23 56 0
      0 0 0 0
      pair_query1181.permutations pair_query1321.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1181 pair1321
        1181 1321 19 2 5 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1181 pair_query1321
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 23 56 51
        36 2 25 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1363 ordered_query3803
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0715 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 56 23 51
        55 3 5 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1396 ordered_query1592
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 23 56 20
        55 3 8 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3440 ordered_query3772
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 56 23 20
        36 2 6 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3473 ordered_query1561
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0188 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1181_1600 :
    rowColumnCheck integerGrams directData pair1181 1600 = true := by
  apply row_decoded_column integerGrams directData pair1181 pair1600
    1600 pair_query1600.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair1600
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1181 pair1600
      20 51 30 55 0
      0 0 0 0
      pair_query1181.permutations pair_query1600.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1181 pair1600
        1181 1600 19 2 5 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1181 pair_query1600
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 30 55 51
        38 2 21 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1370 ordered_query3736
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0603 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 55 30 51
        53 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1395 ordered_query2061
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 30 55 20
        53 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3447 ordered_query3705
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 55 30 20
        38 2 6 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3472 ordered_query2030
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0192 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1181_1840 :
    rowColumnCheck integerGrams directData pair1181 1840 = true := by
  apply row_decoded_column integerGrams directData pair1181 pair1840
    1840 pair_query1840.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair1840
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1181 pair1840
      20 51 37 64 0
      0 0 0 0
      pair_query1181.permutations pair_query1840.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1181 pair1840
        1181 1840 19 2 5 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1181 pair_query1840
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 37 64 51
        7 3 2 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1377 ordered_query4339
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 64 37 51
        20 2 5 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1404 ordered_query2530
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 37 64 20
        20 2 21 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3454 ordered_query4308
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0602 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 64 37 20
        7 3 14 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3481 ordered_query2499
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1181_2015 :
    rowColumnCheck integerGrams directData pair1181 2015 = true := by
  apply row_decoded_column integerGrams directData pair1181 pair2015
    2015 pair_query2015.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair2015
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1181 pair2015
      20 51 44 57 0
      0 0 0 0
      pair_query1181.permutations pair_query2015.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1181 pair2015
        1181 2015 19 2 5 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1181 pair_query2015
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 44 57 51
        5 2 5 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1384 ordered_query3870
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 57 44 51
        22 3 2 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1397 ordered_query2999
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 44 57 20
        22 3 14 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3461 ordered_query3839
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 57 44 20
        5 2 21 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3474 ordered_query2968
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0602 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1181_2046 :
    rowColumnCheck integerGrams directData pair1181 2046 = true := by
  apply row_decoded_column integerGrams directData pair1181 pair2046
    2046 pair_query2046.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair2046
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1181 pair2046
      20 51 45 66 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1181.permutations pair_query2046.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1181 pair2046
        1181 2046 19 2 5 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1181 pair_query2046
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 45 66 51
        37 3 6 17 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1385 ordered_query4473
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 66 45 51
        54 3 5 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1406 ordered_query3066
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 45 66 20
        54 3 14 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3462 ordered_query4442
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 66 45 20
        37 3 14 12 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3483 ordered_query3035
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0264 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1181_2066 :
    rowColumnCheck integerGrams directData pair1181 2066 = true := by
  apply row_decoded_column integerGrams directData pair1181 pair2066
    2066 pair_query2066.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1181 pair2066
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1181 pair2066
      20 51 46 65 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1181.permutations pair_query2066.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1181 pair2066
        1181 2066 19 2 5 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1181 pair_query2066
        holo_map019 holo_dim2 holo_nums2
        entry_holo2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 46 65 51
        39 3 5 17 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1386 ordered_query4406
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 65 46 51
        52 3 6 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1405 ordered_query3133
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 46 65 20
        52 3 14 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3463 ordered_query4375
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 65 46 20
        39 3 14 13 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3482 ordered_query3102
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1182_0780 :
    rowColumnCheck integerGrams directData pair1182 780 = true := by
  apply row_decoded_column integerGrams directData pair1182 pair0780
    780 pair_query0780.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1182 pair0780
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1182 pair0780
      20 52 12 54 0
      0 0 0 0
      pair_query1182.permutations pair_query0780.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1182 pair0780
        1182 780 83 3 4 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1182 pair_query0780
        holo_map083 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 12 54 52
        70 2 18 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1352 ordered_query3670
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0519 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 54 12 52
        21 2 5 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1394 ordered_query0856
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 12 54 20
        21 2 18 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3496 ordered_query3638
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 54 12 20
        70 2 6 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3538 ordered_query0824
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0177 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1182_0989 :
    rowColumnCheck integerGrams directData pair1182 989 = true := by
  apply row_decoded_column integerGrams directData pair1182 pair0989
    989 pair_query0989.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1182 pair0989
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1182 pair0989
      20 52 16 53 0
      0 0 0 0
      pair_query1182.permutations pair_query0989.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1182 pair0989
        1182 989 83 3 4 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1182 pair_query0989
        holo_map083 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 16 53 52
        4 1 14 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1356 ordered_query3603
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 53 16 52
        87 3 3 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1393 ordered_query1124
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 16 53 20
        87 3 8 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3500 ordered_query3571
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 53 16 20
        4 1 28 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3537 ordered_query1092
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1124 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1182_1182 :
    rowColumnCheck integerGrams directData pair1182 1182 = true := by
  apply row_decoded_column integerGrams directData pair1182 pair1182
    1182 pair_query1182.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1182 pair1182
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1182 pair1182
      20 52 20 52 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1182.permutations pair_query1182.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1182 pair1182
        1182 1182 83 3 4 4 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1182 pair_query1182
        holo_map083 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 52 52
        0 0 20 52 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query3536
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1392 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 52 20 52
        83 3 4 4 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1392 ordered_query1392
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 20 52 20
        83 3 9 9 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3504 ordered_query3504
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 52 20 20
        0 0 52 20 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3536 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3504 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1182_1227 :
    rowColumnCheck integerGrams directData pair1182 1227 = true := by
  apply row_decoded_column integerGrams directData pair1182 pair1227
    1227 pair_query1227.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1182 pair1227
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1182 pair1227
      20 52 21 51 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1182.permutations pair_query1227.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1182 pair1227
        1182 1227 83 3 4 3 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1182 pair_query1227
        holo_map083 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 21 51 52
        64 1 34 38 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1361 ordered_query3469
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 51 21 52
        19 2 5 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1391 ordered_query1459
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 21 51 20
        19 2 15 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3505 ordered_query3437
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 51 21 20
        64 1 28 24 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3535 ordered_query1427
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1144 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1182_1268 :
    rowColumnCheck integerGrams directData pair1182 1268 = true := by
  apply row_decoded_column integerGrams directData pair1182 pair1268
    1268 pair_query1268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1182 pair1268
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1182 pair1268
      20 52 22 47 0
      0 0 0 0
      pair_query1182.permutations pair_query1268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1182 pair1268
        1182 1268 83 3 4 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1182 pair_query1268
        holo_map083 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 22 47 52
        68 1 24 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1362 ordered_query3201
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0968 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 47 22 52
        23 3 2 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1387 ordered_query1526
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 22 47 20
        23 3 9 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3506 ordered_query3169
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 47 22 20
        68 1 18 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3531 ordered_query1494
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0754 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1182_1564 :
    rowColumnCheck integerGrams directData pair1182 1564 = true := by
  apply row_decoded_column integerGrams directData pair1182 pair1564
    1564 pair_query1564.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1182 pair1564
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1182 pair1564
      20 52 29 56 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1182.permutations pair_query1564.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1182 pair1564
        1182 1564 83 3 4 5 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1182 pair_query1564
        holo_map083 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 29 56 52
        100 2 26 15 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1369 ordered_query3804
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0743 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 56 29 52
        55 3 5 4 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1396 ordered_query1995
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 29 56 20
        55 3 9 13 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3513 ordered_query3772
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 56 29 20
        100 2 6 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3540 ordered_query1963
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0191 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1182_1801 :
    rowColumnCheck integerGrams directData pair1182 1801 = true := by
  apply row_decoded_column integerGrams directData pair1182 pair1801
    1801 pair_query1801.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1182 pair1801
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1182 pair1801
      20 52 36 55 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1182.permutations pair_query1801.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1182 pair1801
        1182 1801 83 3 4 6 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1182 pair_query1801
        holo_map083 holo_dim3 holo_nums3
        entry_holo3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 36 55 52
        102 2 22 15 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1376 ordered_query3737
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0631 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 55 36 52
        53 3 6 4 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1395 ordered_query2464
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 36 55 20
        53 3 9 12 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3520 ordered_query3705
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 55 36 20
        102 2 6 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3539 ordered_query2432
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0195 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1182_1999 :
    rowColumnCheck integerGrams directData pair1182 1999 = true := by
  apply row_decoded_column integerGrams directData pair1182 pair1999
    1999 pair_query1999.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1182 pair1999
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1182 pair1999
      20 52 43 64 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1182.permutations pair_query1999.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1182 pair1999
        1182 1999 83 3 4 7 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1182 pair_query1999
        holo_map083 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 43 64 52
        71 3 3 17 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1383 ordered_query4340
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 64 43 52
        20 2 5 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1404 ordered_query2933
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 43 64 20
        20 2 22 14 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3527 ordered_query4308
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0630 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 64 43 20
        71 3 14 10 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3548 ordered_query2901
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1182_2021 :
    rowColumnCheck integerGrams directData pair1182 2021 = true := by
  apply row_decoded_column integerGrams directData pair1182 pair2021
    2021 pair_query2021.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1182 pair2021
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1182 pair2021
      20 52 44 63 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1182.permutations pair_query2021.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1182 pair2021
        1182 2021 83 3 4 8 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1182 pair_query2021
        holo_map083 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 44 63 52
        5 2 5 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1384 ordered_query4273
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 63 44 52
        86 3 3 17 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1403 ordered_query3000
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 44 63 20
        86 3 14 10 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3528 ordered_query4241
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 63 44 20
        5 2 22 14 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3547 ordered_query2968
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0630 (by decide +kernel))
  · exact scalar056_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1183_0554 :
    rowColumnCheck integerGrams directData pair1183 554 = true := by
  apply row_decoded_column integerGrams directData pair1183 pair0554
    554 pair_query0554.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1183 pair0554
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1183 pair0554
      20 53 8 54 0
      0 0 0 0
      pair_query1183.permutations pair_query0554.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1183 pair0554
        1183 554 87 3 3 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1183 pair_query0554
        holo_map087 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 8 54 53
        66 2 19 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1348 ordered_query3671
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0547 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 54 8 53
        21 2 5 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1394 ordered_query0589
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 8 54 20
        21 2 19 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3559 ordered_query3638
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 54 8 20
        66 2 6 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3605 ordered_query0556
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0176 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1183_0988 :
    rowColumnCheck integerGrams directData pair1183 988 = true := by
  apply row_decoded_column integerGrams directData pair1183 pair0988
    988 pair_query0988.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1183 pair0988
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1183 pair0988
      20 53 16 52 0
      0 0 0 0
      pair_query1183.permutations pair_query0988.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1183 pair0988
        1183 988 87 3 3 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1183 pair_query0988
        holo_map087 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 16 52 53
        4 1 14 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1356 ordered_query3537
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0588 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 52 16 53
        83 3 4 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1392 ordered_query1125
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 16 52 20
        83 3 8 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3567 ordered_query3504
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 52 16 20
        4 1 38 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3603 ordered_query1092
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1524 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1183_1183 :
    rowColumnCheck integerGrams directData pair1183 1183 = true := by
  apply row_decoded_column integerGrams directData pair1183 pair1183
    1183 pair_query1183.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1183 pair1183
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1183 pair1183
      20 53 20 53 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1183.permutations pair_query1183.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1183 pair1183
        1183 1183 87 3 3 3 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1183 pair_query1183
        holo_map087 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 53 53
        0 0 20 53 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query3604
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1393 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 53 20 53
        87 3 3 3 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1393 ordered_query1393
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 20 53 20
        87 3 10 10 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3571 ordered_query3571
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 53 20 20
        0 0 53 20 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3604 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3571 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1183_1223 :
    rowColumnCheck integerGrams directData pair1183 1223 = true := by
  apply row_decoded_column integerGrams directData pair1183 pair1223
    1223 pair_query1223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1183 pair1223
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1183 pair1223
      20 53 21 47 0
      0 0 0 0
      pair_query1183.permutations pair_query1223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1183 pair1223
        1183 1223 87 3 3 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1183 pair_query1223
        holo_map087 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 21 47 53
        64 1 34 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1361 ordered_query3202
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1368 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 47 21 53
        23 3 2 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1387 ordered_query1460
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 21 47 20
        23 3 10 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3572 ordered_query3169
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 47 21 20
        64 1 18 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3598 ordered_query1427
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0744 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1183_1272 :
    rowColumnCheck integerGrams directData pair1183 1272 = true := by
  apply row_decoded_column integerGrams directData pair1183 pair1272
    1272 pair_query1272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1183 pair1272
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1183 pair1272
      20 53 22 51 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1183.permutations pair_query1272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1183 pair1272
        1183 1272 87 3 3 4 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1183 pair_query1272
        holo_map087 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 22 51 53
        68 1 24 28 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1362 ordered_query3470
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0988 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 51 22 53
        19 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1391 ordered_query1527
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 22 51 20
        19 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3573 ordered_query3437
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 51 22 20
        68 1 38 34 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3602 ordered_query1494
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1554 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1183_1526 :
    rowColumnCheck integerGrams directData pair1183 1526 = true := by
  apply row_decoded_column integerGrams directData pair1183 pair1526
    1526 pair_query1526.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1183 pair1526
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1183 pair1526
      20 53 28 56 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1183.permutations pair_query1526.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1183 pair1526
        1183 1526 87 3 3 5 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1183 pair_query1526
        holo_map087 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 28 56 53
        96 2 27 15 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1368 ordered_query3805
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0771 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 56 28 53
        55 3 5 3 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1396 ordered_query1929
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 28 56 20
        55 3 10 13 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3579 ordered_query3772
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 56 28 20
        96 2 6 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3607 ordered_query1896
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0190 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1183_1770 :
    rowColumnCheck integerGrams directData pair1183 1770 = true := by
  apply row_decoded_column integerGrams directData pair1183 pair1770
    1770 pair_query1770.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1183 pair1770
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1183 pair1770
      20 53 35 55 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1183.permutations pair_query1770.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1183 pair1770
        1183 1770 87 3 3 6 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1183 pair_query1770
        holo_map087 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 35 55 53
        98 2 23 15 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1375 ordered_query3738
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0659 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 55 35 53
        53 3 6 3 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1395 ordered_query2398
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 35 55 20
        53 3 10 12 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3586 ordered_query3705
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 55 35 20
        98 2 6 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3606 ordered_query2365
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0194 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1183_1975 :
    rowColumnCheck integerGrams directData pair1183 1975 = true := by
  apply row_decoded_column integerGrams directData pair1183 pair1975
    1975 pair_query1975.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1183 pair1975
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1183 pair1975
      20 53 42 64 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1183.permutations pair_query1975.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1183 pair1975
        1183 1975 87 3 3 7 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1183 pair_query1975
        holo_map087 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 42 64 53
        67 3 4 17 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1382 ordered_query4341
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 64 42 53
        20 2 5 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1404 ordered_query2867
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 42 64 20
        20 2 23 14 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3593 ordered_query4308
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0658 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 64 42 20
        67 3 14 9 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3615 ordered_query2834
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0261 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1183_2020 :
    rowColumnCheck integerGrams directData pair1183 2020 = true := by
  apply row_decoded_column integerGrams directData pair1183 pair2020
    2020 pair_query2020.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1183 pair2020
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1183 pair2020
      20 53 44 62 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1183.permutations pair_query2020.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1183 pair2020
        1183 2020 87 3 3 8 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1183 pair_query2020
        holo_map087 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 44 62 53
        5 2 5 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1384 ordered_query4207
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 62 44 53
        82 3 4 17 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1402 ordered_query3001
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 44 62 20
        82 3 14 9 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3595 ordered_query4174
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 62 44 20
        5 2 23 14 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3613 ordered_query2968
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0658 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1184_0051 :
    rowColumnCheck integerGrams directData pair1184 51 = true := by
  apply row_decoded_column integerGrams directData pair1184 pair0051
    51 pair_query0051.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair0051
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1184 pair0051
      20 54 0 51 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1184.permutations pair_query0051.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1184 pair0051
        1184 51 21 2 5 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1184 pair_query0051
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 0 51 54
        6 2 17 6 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1340 ordered_query3471
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0482 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 51 0 54
        19 2 5 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1391 ordered_query0054
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 0 51 20
        19 2 17 14 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3618 ordered_query3437
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0490 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 51 0 20
        6 2 15 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3669 ordered_query0020
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0420 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1184_0305 :
    rowColumnCheck integerGrams directData pair1184 305 = true := by
  apply row_decoded_column integerGrams directData pair1184 pair0305
    305 pair_query0305.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair0305
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1184 pair0305
      20 54 4 47 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1184.permutations pair_query0305.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1184 pair0305
        1184 305 21 2 5 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1184 pair_query0305
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 47 54
        2 1 14 8 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1344 ordered_query3203
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 47 4 54
        23 3 2 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1387 ordered_query0322
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 4 47 20
        23 3 11 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3622 ordered_query3169
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 47 4 20
        2 1 18 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3665 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0724 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1184_0368 :
    rowColumnCheck integerGrams directData pair1184 368 = true := by
  apply row_decoded_column integerGrams directData pair1184 pair0368
    368 pair_query0368.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair0368
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1184 pair0368
      20 54 5 48 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1184.permutations pair_query0368.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1184 pair0368
        1184 368 21 2 5 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1184 pair_query0368
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 5 48 54
        10 2 11 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1345 ordered_query3270
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 48 5 54
        31 4 2 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1388 ordered_query0389
        mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 5 48 20
        31 4 5 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3623 ordered_query3236
        mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 48 5 20
        10 2 15 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3666 ordered_query0355
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0422 (by decide +kernel))
  · exact scalar063_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1184_0430 :
    rowColumnCheck integerGrams directData pair1184 430 = true := by
  apply row_decoded_column integerGrams directData pair1184 pair0430
    430 pair_query0430.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair0430
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1184 pair0430
      20 54 6 49 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1184.permutations pair_query0430.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1184 pair0430
        1184 430 21 2 5 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1184 pair_query0430
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 6 49 54
        138 2 11 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1346 ordered_query3337
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 49 6 54
        159 4 2 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1389 ordered_query0456
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 6 49 20
        159 4 5 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3624 ordered_query3303
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 49 6 20
        138 2 15 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3667 ordered_query0422
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0422 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1184_0491 :
    rowColumnCheck integerGrams directData pair1184 491 = true := by
  apply row_decoded_column integerGrams directData pair1184 pair0491
    491 pair_query0491.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair0491
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1184 pair0491
      20 54 7 50 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1184.permutations pair_query0491.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1184 pair0491
        1184 491 21 2 5 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1184 pair_query0491
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 7 50 54
        130 2 11 6 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1347 ordered_query3404
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 50 7 54
        151 4 2 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1390 ordered_query0523
        mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 7 50 20
        151 4 5 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3625 ordered_query3370
        mixed_map151 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 50 7 20
        130 2 15 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3668 ordered_query0489
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0422 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1184_0553 :
    rowColumnCheck integerGrams directData pair1184 553 = true := by
  apply row_decoded_column integerGrams directData pair1184 pair0553
    553 pair_query0553.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair0553
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1184 pair0553
      20 54 8 53 0
      0 0 0 0
      pair_query1184.permutations pair_query0553.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1184 pair0553
        1184 553 21 2 5 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1184 pair_query0553
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 8 53 54
        66 2 19 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1348 ordered_query3605
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 53 8 54
        87 3 3 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1393 ordered_query0590
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 8 53 20
        87 3 11 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3626 ordered_query3571
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 53 8 20
        66 2 15 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3671 ordered_query0556
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0428 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1184_0778 :
    rowColumnCheck integerGrams directData pair1184 778 = true := by
  apply row_decoded_column integerGrams directData pair1184 pair0778
    778 pair_query0778.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair0778
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1184 pair0778
      20 54 12 52 0
      0 0 0 0
      pair_query1184.permutations pair_query0778.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1184 pair0778
        1184 778 21 2 5 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1184 pair_query0778
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 12 52 54
        70 2 18 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1352 ordered_query3538
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0510 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 52 12 54
        83 3 4 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1392 ordered_query0858
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 12 52 20
        83 3 11 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3630 ordered_query3504
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 52 12 20
        70 2 15 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3670 ordered_query0824
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0429 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1184_1184 :
    rowColumnCheck integerGrams directData pair1184 1184 = true := by
  apply row_decoded_column integerGrams directData pair1184 pair1184
    1184 pair_query1184.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair1184
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1184 pair1184
      20 54 20 54 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1184.permutations pair_query1184.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1184 pair1184
        1184 1184 21 2 5 5 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1184 pair_query1184
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 54 54
        0 0 20 54 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1394 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 54 20 54
        21 2 5 5 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1394 ordered_query1394
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 20 54 20
        21 2 14 14 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3638 ordered_query3638
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 20 20
        0 0 54 20 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3638 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1184_1486 :
    rowColumnCheck integerGrams directData pair1184 1486 = true := by
  apply row_decoded_column integerGrams directData pair1184 pair1486
    1486 pair_query1486.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair1486
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1184 pair1486
      20 54 27 55 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1184.permutations pair_query1486.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1184 pair1486
        1184 1486 21 2 5 6 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1184 pair_query1486
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 55 54
        32 1 34 28 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1367 ordered_query3739
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 55 27 54
        53 3 6 5 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1395 ordered_query1863
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 27 55 20
        53 3 13 12 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3645 ordered_query3705
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 55 27 20
        32 1 38 24 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3673 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1544 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1184_1739 :
    rowColumnCheck integerGrams directData pair1184 1739 = true := by
  apply row_decoded_column integerGrams directData pair1184 pair1739
    1739 pair_query1739.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair1739
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1184 pair1739
      20 54 34 56 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1184.permutations pair_query1739.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1184 pair1739
        1184 1739 21 2 5 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1184 pair_query1739
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 34 56 54
        34 1 24 38 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1374 ordered_query3806
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0998 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 56 34 54
        55 3 5 6 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1396 ordered_query2332
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 34 56 20
        55 3 12 13 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3652 ordered_query3772
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 56 34 20
        34 1 28 34 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3674 ordered_query2298
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1154 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1184_1837 :
    rowColumnCheck integerGrams directData pair1184 1837 = true := by
  apply row_decoded_column integerGrams directData pair1184 pair1837
    1837 pair_query1837.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair1837
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1184 pair1837
      20 54 37 61 0
      0 0 0 0
      pair_query1184.permutations pair_query1837.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1184 pair1837
        1184 1837 21 2 5 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1184 pair_query1837
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 37 61 54
        7 3 2 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1377 ordered_query4141
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 61 37 54
        18 2 5 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1401 ordered_query2533
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 37 61 20
        18 2 21 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3655 ordered_query4107
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0602 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 61 37 20
        7 3 15 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3679 ordered_query2499
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0277 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1184_1943 :
    rowColumnCheck integerGrams directData pair1184 1943 = true := by
  apply row_decoded_column integerGrams directData pair1184 pair1943
    1943 pair_query1943.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair1943
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1184 pair1943
      20 54 41 57 0
      0 0 0 0
      pair_query1184.permutations pair_query1943.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1184 pair1943
        1184 1943 21 2 5 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1184 pair_query1943
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 41 57 54
        3 2 5 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1381 ordered_query3873
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 57 41 54
        22 3 2 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1397 ordered_query2801
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 41 57 20
        22 3 15 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3659 ordered_query3839
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 57 41 20
        3 2 21 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3675 ordered_query2767
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0602 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1184_1974 :
    rowColumnCheck integerGrams directData pair1184 1974 = true := by
  apply row_decoded_column integerGrams directData pair1184 pair1974
    1974 pair_query1974.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair1974
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1184 pair1974
      20 54 42 63 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1184.permutations pair_query1974.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1184 pair1974
        1184 1974 21 2 5 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1184 pair_query1974
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 42 63 54
        67 3 4 16 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1382 ordered_query4275
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 63 42 54
        86 3 3 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1403 ordered_query2868
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 42 63 20
        86 3 15 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3660 ordered_query4241
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 63 42 20
        67 3 15 9 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3681 ordered_query2834
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0279 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1184_1997 :
    rowColumnCheck integerGrams directData pair1184 1997 = true := by
  apply row_decoded_column integerGrams directData pair1184 pair1997
    1997 pair_query1997.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1184 pair1997
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1184 pair1997
      20 54 43 62 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1184.permutations pair_query1997.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1184 pair1997
        1184 1997 21 2 5 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1184 pair_query1997
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 43 62 54
        71 3 3 16 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1383 ordered_query4208
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 62 43 54
        82 3 4 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1402 ordered_query2935
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 43 62 20
        82 3 15 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3661 ordered_query4174
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 62 43 20
        71 3 15 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3680 ordered_query2901
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1185_0314 :
    rowColumnCheck integerGrams directData pair1185 314 = true := by
  apply row_decoded_column integerGrams directData pair1185 pair0314
    314 pair_query0314.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1185 pair0314
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1185 pair0314
      20 55 4 56 0
      0 0 0 0
      pair_query1185.permutations pair_query0314.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1185 pair0314
        1185 314 53 3 6 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1185 pair_query0314
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 56 55
        2 1 14 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1344 ordered_query3807
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 56 4 55
        55 3 5 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1396 ordered_query0323
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 4 56 20
        55 3 11 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3689 ordered_query3772
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 56 4 20
        2 1 28 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3741 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1124 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1185_1185 :
    rowColumnCheck integerGrams directData pair1185 1185 = true := by
  apply row_decoded_column integerGrams directData pair1185 pair1185
    1185 pair_query1185.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1185 pair1185
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1185 pair1185
      20 55 20 55 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1185.permutations pair_query1185.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1185 pair1185
        1185 1185 53 3 6 6 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1185 pair_query1185
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 55 55
        0 0 20 55 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query3740
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1395 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 55 20 55
        53 3 6 6 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1395 ordered_query1395
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 20 55 20
        53 3 12 12 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3705 ordered_query3705
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 55 20 20
        0 0 55 20 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3740 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3705 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1185_1485 :
    rowColumnCheck integerGrams directData pair1185 1485 = true := by
  apply row_decoded_column integerGrams directData pair1185 pair1485
    1485 pair_query1485.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1185 pair1485
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1185 pair1485
      20 55 27 54 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1185.permutations pair_query1485.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1185 pair1485
        1185 1485 53 3 6 5 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1185 pair_query1485
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 54 55
        32 1 34 38 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1367 ordered_query3673
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 54 27 55
        21 2 5 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1394 ordered_query1864
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 27 54 20
        21 2 15 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3712 ordered_query3638
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 54 27 20
        32 1 28 24 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3739 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1144 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1185_1596 :
    rowColumnCheck integerGrams directData pair1185 1596 = true := by
  apply row_decoded_column integerGrams directData pair1185 pair1596
    1596 pair_query1596.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1185 pair1596
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1185 pair1596
      20 55 30 51 0
      0 0 0 0
      pair_query1185.permutations pair_query1596.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1185 pair1596
        1185 1596 53 3 6 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1185 pair_query1596
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 30 51 55
        38 2 21 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1370 ordered_query3472
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0594 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 51 30 55
        19 2 5 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1391 ordered_query2065
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 30 51 20
        19 2 18 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3715 ordered_query3437
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 51 30 20
        38 2 15 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3736 ordered_query2030
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0444 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1185_1730 :
    rowColumnCheck integerGrams directData pair1185 1730 = true := by
  apply row_decoded_column integerGrams directData pair1185 pair1730
    1730 pair_query1730.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1185 pair1730
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1185 pair1730
      20 55 34 47 0
      0 0 0 0
      pair_query1185.permutations pair_query1730.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1185 pair1730
        1185 1730 53 3 6 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1185 pair_query1730
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 34 47 55
        34 1 24 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1374 ordered_query3204
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0968 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 47 34 55
        23 3 2 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1387 ordered_query2333
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 34 47 20
        23 3 12 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3719 ordered_query3169
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 47 34 20
        34 1 18 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3732 ordered_query2298
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0754 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1185_1768 :
    rowColumnCheck integerGrams directData pair1185 1768 = true := by
  apply row_decoded_column integerGrams directData pair1185 pair1768
    1768 pair_query1768.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1185 pair1768
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1185 pair1768
      20 55 35 53 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1185.permutations pair_query1768.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1185 pair1768
        1185 1768 53 3 6 3 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1185 pair_query1768
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 35 53 55
        98 2 23 6 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1375 ordered_query3606
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0650 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 53 35 55
        87 3 3 6 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1393 ordered_query2400
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 35 53 20
        87 3 12 10 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3720 ordered_query3571
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 53 35 20
        98 2 15 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3738 ordered_query2365
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0446 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1185_1798 :
    rowColumnCheck integerGrams directData pair1185 1798 = true := by
  apply row_decoded_column integerGrams directData pair1185 pair1798
    1798 pair_query1798.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1185 pair1798
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1185 pair1798
      20 55 36 52 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1185.permutations pair_query1798.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1185 pair1798
        1185 1798 53 3 6 4 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1185 pair_query1798
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 36 52 55
        102 2 22 6 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1376 ordered_query3539
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0622 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 52 36 55
        83 3 4 6 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1392 ordered_query2467
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 36 52 20
        83 3 12 9 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3721 ordered_query3504
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 52 36 20
        102 2 15 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3737 ordered_query2432
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0447 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1185_1952 :
    rowColumnCheck integerGrams directData pair1185 1952 = true := by
  apply row_decoded_column integerGrams directData pair1185 pair1952
    1952 pair_query1952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1185 pair1952
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1185 pair1952
      20 55 41 66 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1185.permutations pair_query1952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1185 pair1952
        1185 1952 53 3 6 7 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1185 pair_query1952
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 41 66 55
        3 2 5 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1381 ordered_query4477
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 66 41 55
        54 3 5 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1406 ordered_query2802
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 41 66 20
        54 3 15 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3726 ordered_query4442
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 66 41 20
        3 2 22 14 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3751 ordered_query2767
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0630 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1185_2062 :
    rowColumnCheck integerGrams directData pair1185 2062 = true := by
  apply row_decoded_column integerGrams directData pair1185 pair2062
    2062 pair_query2062.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1185 pair2062
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1185 pair2062
      20 55 46 61 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1185.permutations pair_query2062.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1185 pair2062
        1185 2062 53 3 6 8 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1185 pair_query2062
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 46 61 55
        39 3 5 16 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1386 ordered_query4142
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 61 46 55
        18 2 5 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1401 ordered_query3137
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 46 61 20
        18 2 22 14 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3731 ordered_query4107
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0630 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 61 46 20
        39 3 15 13 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3746 ordered_query3102
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0283 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1186_0313 :
    rowColumnCheck integerGrams directData pair1186 313 = true := by
  apply row_decoded_column integerGrams directData pair1186 pair0313
    313 pair_query0313.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1186 pair0313
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1186 pair0313
      20 56 4 55 0
      0 0 0 0
      pair_query1186.permutations pair_query0313.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1186 pair0313
        1186 313 55 3 5 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1186 pair_query0313
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 55 56
        2 1 14 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1344 ordered_query3741
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0588 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 55 4 56
        53 3 6 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1395 ordered_query0324
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 4 55 20
        53 3 11 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3756 ordered_query3705
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 55 4 20
        2 1 38 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3807 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1524 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1186_1186 :
    rowColumnCheck integerGrams directData pair1186 1186 = true := by
  apply row_decoded_column integerGrams directData pair1186 pair1186
    1186 pair_query1186.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1186 pair1186
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1186 pair1186
      20 56 20 56 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1186.permutations pair_query1186.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1186 pair1186
        1186 1186 55 3 5 5 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1186 pair_query1186
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 56 56
        0 0 20 56 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1396 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 56 20 56
        55 3 5 5 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1396 ordered_query1396
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 20 56 20
        55 3 13 13 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3772 ordered_query3772
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 20 20
        0 0 56 20 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3808 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3772 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1186_1316 :
    rowColumnCheck integerGrams directData pair1186 1316 = true := by
  apply row_decoded_column integerGrams directData pair1186 pair1316
    1316 pair_query1316.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1186 pair1316
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1186 pair1316
      20 56 23 51 0
      0 0 0 0
      pair_query1186.permutations pair_query1316.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1186 pair1316
        1186 1316 55 3 5 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1186 pair_query1316
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 23 51 56
        36 2 25 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1363 ordered_query3473
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0706 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 51 23 56
        19 2 5 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1391 ordered_query1597
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 23 51 20
        19 2 19 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3775 ordered_query3437
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 51 23 20
        36 2 15 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3803 ordered_query1561
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0440 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1186_1478 :
    rowColumnCheck integerGrams directData pair1186 1478 = true := by
  apply row_decoded_column integerGrams directData pair1186 pair1478
    1478 pair_query1478.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1186 pair1478
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1186 pair1478
      20 56 27 47 0
      0 0 0 0
      pair_query1186.permutations pair_query1478.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1186 pair1478
        1186 1478 55 3 5 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1186 pair_query1478
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 47 56
        32 1 34 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1367 ordered_query3205
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1368 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 47 27 56
        23 3 2 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1387 ordered_query1865
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 27 47 20
        23 3 13 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3779 ordered_query3169
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 47 27 20
        32 1 18 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3799 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0744 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1186_1523 :
    rowColumnCheck integerGrams directData pair1186 1523 = true := by
  apply row_decoded_column integerGrams directData pair1186 pair1523
    1523 pair_query1523.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1186 pair1523
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1186 pair1523
      20 56 28 53 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1186.permutations pair_query1523.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1186 pair1523
        1186 1523 55 3 5 3 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1186 pair_query1523
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 28 53 56
        96 2 27 6 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1368 ordered_query3607
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0762 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 53 28 56
        87 3 3 5 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1393 ordered_query1932
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 28 53 20
        87 3 13 10 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3780 ordered_query3571
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 53 28 20
        96 2 15 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3805 ordered_query1896
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0442 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1186_1560 :
    rowColumnCheck integerGrams directData pair1186 1560 = true := by
  apply row_decoded_column integerGrams directData pair1186 pair1560
    1560 pair_query1560.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1186 pair1560
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1186 pair1560
      20 56 29 52 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1186.permutations pair_query1560.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1186 pair1560
        1186 1560 55 3 5 4 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1186 pair_query1560
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 29 52 56
        100 2 26 6 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1369 ordered_query3540
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0734 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 52 29 56
        83 3 4 5 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1392 ordered_query1999
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 29 52 20
        83 3 13 9 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3781 ordered_query3504
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 52 29 20
        100 2 15 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3804 ordered_query1963
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0443 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1186_1737 :
    rowColumnCheck integerGrams directData pair1186 1737 = true := by
  apply row_decoded_column integerGrams directData pair1186 pair1737
    1737 pair_query1737.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1186 pair1737
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1186 pair1737
      20 56 34 54 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1186.permutations pair_query1737.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1186 pair1737
        1186 1737 55 3 5 6 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1186 pair_query1737
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 34 54 56
        34 1 24 28 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1374 ordered_query3674
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0988 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 54 34 56
        21 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1394 ordered_query2334
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 34 54 20
        21 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3786 ordered_query3638
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 54 34 20
        34 1 38 34 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3806 ordered_query2298
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1554 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1186_1951 :
    rowColumnCheck integerGrams directData pair1186 1951 = true := by
  apply row_decoded_column integerGrams directData pair1186 pair1951
    1951 pair_query1951.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1186 pair1951
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1186 pair1951
      20 56 41 65 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1186.permutations pair_query1951.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1186 pair1951
        1186 1951 55 3 5 7 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1186 pair_query1951
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 41 65 56
        3 2 5 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1381 ordered_query4411
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 65 41 56
        52 3 6 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1405 ordered_query2803
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 41 65 20
        52 3 15 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3793 ordered_query4375
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 65 41 20
        3 2 23 14 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3817 ordered_query2767
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0658 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1186_2041 :
    rowColumnCheck integerGrams directData pair1186 2041 = true := by
  apply row_decoded_column integerGrams directData pair1186 pair2041
    2041 pair_query2041.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1186 pair2041
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1186 pair2041
      20 56 45 61 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1186.permutations pair_query2041.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1186 pair2041
        1186 2041 55 3 5 8 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1186 pair_query2041
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 45 61 56
        37 3 6 16 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1385 ordered_query4143
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 61 45 56
        18 2 5 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1401 ordered_query3071
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 45 61 20
        18 2 23 14 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3797 ordered_query4107
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0658 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 61 45 20
        37 3 15 12 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3813 ordered_query3035
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1187_0322 :
    rowColumnCheck integerGrams directData pair1187 322 = true := by
  apply row_decoded_column integerGrams directData pair1187 pair0322
    322 pair_query0322.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1187 pair0322
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1187 pair0322
      20 57 4 64 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1187.permutations pair_query0322.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1187 pair0322
        1187 322 22 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1187 pair_query0322
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 64 57
        2 1 14 19 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1344 ordered_query4345
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 64 4 57
        20 2 5 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1404 ordered_query0325
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 4 64 20
        20 2 10 14 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3823 ordered_query4308
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 64 4 20
        2 1 9 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3883 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0364 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1187_0997 :
    rowColumnCheck integerGrams directData pair1187 997 = true := by
  apply row_decoded_column integerGrams directData pair1187 pair0997
    997 pair_query0997.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1187 pair0997
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1187 pair0997
      20 57 16 61 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1187.permutations pair_query0997.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1187 pair0997
        1187 997 22 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1187 pair_query0997
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 16 61 57
        4 1 14 19 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1356 ordered_query4144
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 61 16 57
        18 2 5 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1401 ordered_query1129
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 16 61 20
        18 2 10 14 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3835 ordered_query4107
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 61 16 20
        4 1 9 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3880 ordered_query1092
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0364 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1187_1187 :
    rowColumnCheck integerGrams directData pair1187 1187 = true := by
  apply row_decoded_column integerGrams directData pair1187 pair1187
    1187 pair_query1187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1187 pair1187
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1187 pair1187
      20 57 20 57 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query1187.permutations pair_query1187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1187 pair1187
        1187 1187 22 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1187 pair_query1187
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 57 57
        0 0 20 57 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1360 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1397 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 57 20 57
        22 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1397 ordered_query1397
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 20 57 20
        22 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query3839 ordered_query3839
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 20 20
        0 0 57 20 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3876 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3839 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_1187_1239 :
    rowColumnCheck integerGrams directData pair1187 1239 = true := by
  apply row_decoded_column integerGrams directData pair1187 pair1239
    1239 pair_query1239.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1187 pair1239
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1187 pair1239
      20 57 21 63 0
      0 0 0 0
      pair_query1187.permutations pair_query1239.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1187 pair1239
        1187 1239 22 3 2 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1187 pair_query1239
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 21 63 57
        64 1 34 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1361 ordered_query4278
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 63 21 57
        86 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1403 ordered_query1464
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 21 63 20
        86 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3840 ordered_query4241
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 63 21 20
        64 1 9 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3882 ordered_query1427
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0384 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1187_1283 :
    rowColumnCheck integerGrams directData pair1187 1283 = true := by
  apply row_decoded_column integerGrams directData pair1187 pair1283
    1283 pair_query1283.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1187 pair1283
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1187 pair1283
      20 57 22 62 0
      0 0 0 0
      pair_query1187.permutations pair_query1283.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1187 pair1283
        1187 1283 22 3 2 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1187 pair_query1283
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 22 62 57
        68 1 24 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1362 ordered_query4211
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0979 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 62 22 57
        82 3 4 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1402 ordered_query1531
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 22 62 20
        82 3 7 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3841 ordered_query4174
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 62 22 20
        68 1 9 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3881 ordered_query1494
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0394 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1187_1497 :
    rowColumnCheck integerGrams directData pair1187 1497 = true := by
  apply row_decoded_column integerGrams directData pair1187 pair1497
    1497 pair_query1497.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1187 pair1497
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1187 pair1497
      20 57 27 66 0
      0 0 0 0
      pair_query1187.permutations pair_query1497.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1187 pair1497
        1187 1497 22 3 2 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1187 pair_query1497
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 66 57
        32 1 34 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1367 ordered_query4479
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 66 27 57
        54 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1406 ordered_query1866
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 27 66 20
        54 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3846 ordered_query4442
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 66 27 20
        32 1 9 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3885 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0384 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1187_1748 :
    rowColumnCheck integerGrams directData pair1187 1748 = true := by
  apply row_decoded_column integerGrams directData pair1187 pair1748
    1748 pair_query1748.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1187 pair1748
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1187 pair1748
      20 57 34 65 0
      0 0 0 0
      pair_query1187.permutations pair_query1748.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1187 pair1748
        1187 1748 22 3 2 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1187 pair_query1748
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 34 65 57
        34 1 24 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1374 ordered_query4412
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0979 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 65 34 57
        52 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1405 ordered_query2335
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 34 65 20
        52 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3853 ordered_query4375
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 65 34 20
        34 1 9 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3884 ordered_query2298
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0394 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1187_1940 :
    rowColumnCheck integerGrams directData pair1187 1940 = true := by
  apply row_decoded_column integerGrams directData pair1187 pair1940
    1940 pair_query1940.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1187 pair1940
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1187 pair1940
      20 57 41 54 0
      0 0 0 0
      pair_query1187.permutations pair_query1940.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1187 pair1940
        1187 1940 22 3 2 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1187 pair_query1940
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 41 54 57
        3 2 5 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1381 ordered_query3675
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 54 41 57
        21 2 5 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1394 ordered_query2804
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 41 54 20
        21 2 24 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3860 ordered_query3638
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0686 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 54 41 20
        3 2 24 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3873 ordered_query2767
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0686 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1187_2009 :
    rowColumnCheck integerGrams directData pair1187 2009 = true := by
  apply row_decoded_column integerGrams directData pair1187 pair2009
    2009 pair_query2009.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1187 pair2009
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1187 pair2009
      20 57 44 51 0
      0 0 0 0
      pair_query1187.permutations pair_query2009.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1187 pair2009
        1187 2009 22 3 2 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1187 pair_query2009
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 44 51 57
        5 2 5 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1384 ordered_query3474
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 51 44 57
        19 2 5 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1391 ordered_query3005
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 44 51 20
        19 2 24 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3863 ordered_query3437
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0686 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 51 44 20
        5 2 24 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3870 ordered_query2968
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0686 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1188_0384 :
    rowColumnCheck integerGrams directData pair1188 384 = true := by
  apply row_decoded_column integerGrams directData pair1188 pair0384
    384 pair_query0384.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1188 pair0384
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1188 pair0384
      20 58 5 64 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1188.permutations pair_query0384.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1188 pair0384
        1188 384 30 4 2 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1188 pair_query0384
        holo_map030 holo_dim4 holo_nums4
        entry_holo4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 5 64 58
        10 2 11 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1345 ordered_query4346
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0324 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 64 5 58
        20 2 5 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1404 ordered_query0393
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 5 64 20
        20 2 11 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3891 ordered_query4308
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 64 5 20
        10 2 7 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3950 ordered_query0355
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0198 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1188_1047 :
    rowColumnCheck integerGrams directData pair1188 1047 = true := by
  apply row_decoded_column integerGrams directData pair1188 pair1047
    1047 pair_query1047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1188 pair1047
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1188 pair1047
      20 58 17 61 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1188.permutations pair_query1047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1188 pair1047
        1188 1047 30 4 2 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1188 pair_query1047
        holo_map030 holo_dim4 holo_nums4
        entry_holo4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 17 61 58
        12 2 11 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1357 ordered_query4145
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0324 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 61 17 58
        18 2 5 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1401 ordered_query1197
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 17 61 20
        18 2 11 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3903 ordered_query4107
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 61 17 20
        12 2 7 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3947 ordered_query1159
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0198 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1188_1188 :
    rowColumnCheck integerGrams directData pair1188 1188 = true := by
  apply row_decoded_column integerGrams directData pair1188 pair1188
    1188 pair_query1188.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1188 pair1188
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1188 pair1188
      20 58 20 58 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1188.permutations pair_query1188.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1188 pair1188
        1188 1188 30 4 2 2 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1188 pair_query1188
        holo_map030 holo_dim4 holo_nums4
        entry_holo4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 58 58
        0 0 20 58 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query3944
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 58 20 58
        30 4 2 2 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1398 ordered_query1398
        mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 20 58 20
        30 4 3 3 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3906 ordered_query3906
        mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 58 20 20
        0 0 58 20 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query3944 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3906 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1189_0445 :
    rowColumnCheck integerGrams directData pair1189 445 = true := by
  apply row_decoded_column integerGrams directData pair1189 pair0445
    445 pair_query0445.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1189 pair0445
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1189 pair0445
      20 59 6 64 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1189.permutations pair_query0445.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1189 pair0445
        1189 445 158 4 2 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1189 pair_query0445
        holo_map158 holo_dim4 holo_nums4
        entry_holo4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 6 64 59
        138 2 11 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1346 ordered_query4347
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0324 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 64 6 59
        20 2 5 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1404 ordered_query0461
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 6 64 20
        20 2 12 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3959 ordered_query4308
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 64 6 20
        138 2 7 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4017 ordered_query0422
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0198 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1189_1096 :
    rowColumnCheck integerGrams directData pair1189 1096 = true := by
  apply row_decoded_column integerGrams directData pair1189 pair1096
    1096 pair_query1096.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1189 pair1096
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1189 pair1096
      20 59 18 61 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1189.permutations pair_query1096.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1189 pair1096
        1189 1096 158 4 2 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1189 pair_query1096
        holo_map158 holo_dim4 holo_nums4
        entry_holo4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 18 61 59
        140 2 11 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1358 ordered_query4146
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0324 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 61 18 59
        18 2 5 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1401 ordered_query1265
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 18 61 20
        18 2 12 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3971 ordered_query4107
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 61 18 20
        140 2 7 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4014 ordered_query1226
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0198 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1189_1189 :
    rowColumnCheck integerGrams directData pair1189 1189 = true := by
  apply row_decoded_column integerGrams directData pair1189 pair1189
    1189 pair_query1189.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1189 pair1189
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1189 pair1189
      20 59 20 59 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1189.permutations pair_query1189.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1189 pair1189
        1189 1189 158 4 2 2 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1189 pair_query1189
        holo_map158 holo_dim4 holo_nums4
        entry_holo4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 59 59
        0 0 20 59 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 59 20 59
        158 4 2 2 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1399 ordered_query1399
        mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 20 59 20
        158 4 3 3 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3973 ordered_query3973
        mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 20 20
        0 0 59 20 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query4012 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3973 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1190_0505 :
    rowColumnCheck integerGrams directData pair1190 505 = true := by
  apply row_decoded_column integerGrams directData pair1190 pair0505
    505 pair_query0505.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1190 pair0505
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1190 pair0505
      20 60 7 64 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1190.permutations pair_query0505.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1190 pair0505
        1190 505 150 4 2 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1190 pair_query0505
        holo_map150 holo_dim4 holo_nums4
        entry_holo4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 7 64 60
        130 2 11 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1347 ordered_query4348
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0324 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 64 7 60
        20 2 5 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1404 ordered_query0529
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 7 64 20
        20 2 13 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4027 ordered_query4308
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 64 7 20
        130 2 7 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4084 ordered_query0489
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0198 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1190_1144 :
    rowColumnCheck integerGrams directData pair1190 1144 = true := by
  apply row_decoded_column integerGrams directData pair1190 pair1144
    1144 pair_query1144.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1190 pair1144
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1190 pair1144
      20 60 19 61 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1190.permutations pair_query1144.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1190 pair1144
        1190 1144 150 4 2 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1190 pair_query1144
        holo_map150 holo_dim4 holo_nums4
        entry_holo4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 19 61 60
        132 2 11 16 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1359 ordered_query4147
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0324 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 61 19 60
        18 2 5 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1401 ordered_query1333
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 19 61 20
        18 2 13 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4039 ordered_query4107
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 61 19 20
        132 2 7 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query4081 ordered_query1293
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0198 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1190_1190 :
    rowColumnCheck integerGrams directData pair1190 1190 = true := by
  apply row_decoded_column integerGrams directData pair1190 pair1190
    1190 pair_query1190.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1190 pair1190
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1190 pair1190
      20 60 20 60 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1190.permutations pair_query1190.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1190 pair1190
        1190 1190 150 4 2 2 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1190 pair_query1190
        holo_map150 holo_dim4 holo_nums4
        entry_holo4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 60 60
        0 0 20 60 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1400 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 60 20 60
        150 4 2 2 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1400 ordered_query1400
        mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 20 60 20
        150 4 3 3 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query4040 ordered_query4040
        mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 20 20
        0 0 60 20 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query4080 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4040 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1191_0064 :
    rowColumnCheck integerGrams directData pair1191 64 = true := by
  apply row_decoded_column integerGrams directData pair1191 pair0064
    64 pair_query0064.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair0064
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1191 pair0064
      20 61 0 64 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1191.permutations pair_query0064.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1191 pair0064
        1191 64 18 2 5 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1191 pair_query0064
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 0 64 61
        6 2 17 16 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1340 ordered_query4349
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 64 0 61
        20 2 5 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1404 ordered_query0061
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 0 64 20
        20 2 17 14 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query4087 ordered_query4308
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0490 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 64 0 20
        6 2 7 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query4151 ordered_query0020
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0196 (by decide +kernel))
  · exact scalar063_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1191_0993 :
    rowColumnCheck integerGrams directData pair1191 993 = true := by
  apply row_decoded_column integerGrams directData pair1191 pair0993
    993 pair_query0993.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair0993
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1191 pair0993
      20 61 16 57 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1191.permutations pair_query0993.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1191 pair0993
        1191 993 18 2 5 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1191 pair_query0993
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 16 57 61
        4 1 14 9 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1356 ordered_query3880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 57 16 61
        22 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1397 ordered_query1133
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 16 57 20
        22 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query4103 ordered_query3839
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 57 16 20
        4 1 19 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query4144 ordered_query1092
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0764 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1191_1044 :
    rowColumnCheck integerGrams directData pair1191 1044 = true := by
  apply row_decoded_column integerGrams directData pair1191 pair1044
    1044 pair_query1044.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair1044
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1191 pair1044
      20 61 17 58 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1191.permutations pair_query1044.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1191 pair1044
        1191 1044 18 2 5 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1191 pair_query1044
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 17 58 61
        12 2 11 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1357 ordered_query3947
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 58 17 61
        30 4 2 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1398 ordered_query1200
        mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 17 58 20
        30 4 4 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4104 ordered_query3906
        mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 58 17 20
        12 2 16 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4145 ordered_query1159
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0450 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1191_1094 :
    rowColumnCheck integerGrams directData pair1191 1094 = true := by
  apply row_decoded_column integerGrams directData pair1191 pair1094
    1094 pair_query1094.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair1094
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1191 pair1094
      20 61 18 59 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1191.permutations pair_query1094.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1191 pair1094
        1191 1094 18 2 5 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1191 pair_query1094
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 18 59 61
        140 2 11 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1358 ordered_query4014
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 59 18 61
        158 4 2 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1399 ordered_query1267
        mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 18 59 20
        158 4 4 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4105 ordered_query3973
        mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 59 18 20
        140 2 16 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4146 ordered_query1226
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0450 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1191_1143 :
    rowColumnCheck integerGrams directData pair1191 1143 = true := by
  apply row_decoded_column integerGrams directData pair1191 pair1143
    1143 pair_query1143.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair1143
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1191 pair1143
      20 61 19 60 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1191.permutations pair_query1143.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1191 pair1143
        1191 1143 18 2 5 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1191 pair_query1143
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 19 60 61
        132 2 11 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1359 ordered_query4081
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 60 19 61
        150 4 2 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1400 ordered_query1334
        mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 19 60 20
        150 4 4 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4106 ordered_query4040
        mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 60 19 20
        132 2 16 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4147 ordered_query1293
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0450 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1191_1191 :
    rowColumnCheck integerGrams directData pair1191 1191 = true := by
  apply row_decoded_column integerGrams directData pair1191 pair1191
    1191 pair_query1191.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair1191
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1191 pair1191
      20 61 20 61 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1191.permutations pair_query1191.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1191 pair1191
        1191 1191 18 2 5 5 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1191 pair_query1191
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 61 61
        0 0 20 61 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1401 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 61 20 61
        18 2 5 5 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1401 ordered_query1401
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 20 61 20
        18 2 14 14 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query4107 ordered_query4107
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 20 20
        0 0 61 20 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query4148 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4107 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1191_1238 :
    rowColumnCheck integerGrams directData pair1191 1238 = true := by
  apply row_decoded_column integerGrams directData pair1191 pair1238
    1238 pair_query1238.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair1238
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1191 pair1238
      20 61 21 62 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1191.permutations pair_query1238.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1191 pair1238
        1191 1238 18 2 5 6 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1191 pair_query1238
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 21 62 61
        64 1 34 29 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1361 ordered_query4215
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 62 21 61
        82 3 4 3 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1402 ordered_query1468
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 21 62 20
        82 3 10 9 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4108 ordered_query4174
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 62 21 20
        64 1 39 24 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4149 ordered_query1427
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1584 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1191_1284 :
    rowColumnCheck integerGrams directData pair1191 1284 = true := by
  apply row_decoded_column integerGrams directData pair1191 pair1284
    1284 pair_query1284.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair1284
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1191 pair1284
      20 61 22 63 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1191.permutations pair_query1284.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1191 pair1284
        1191 1284 18 2 5 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1191 pair_query1284
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 22 63 61
        68 1 24 39 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1362 ordered_query4282
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0999 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 63 22 61
        86 3 3 4 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1403 ordered_query1535
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 22 63 20
        86 3 9 10 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4109 ordered_query4241
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 63 22 20
        68 1 29 34 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4150 ordered_query1494
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1194 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1191_1331 :
    rowColumnCheck integerGrams directData pair1191 1331 = true := by
  apply row_decoded_column integerGrams directData pair1191 pair1331
    1331 pair_query1331.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair1331
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1191 pair1331
      20 61 23 66 0
      0 0 0 0
      pair_query1191.permutations pair_query1331.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1191 pair1331
        1191 1331 18 2 5 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1191 pair_query1331
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 23 66 61
        36 2 25 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1363 ordered_query4483
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0716 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 66 23 61
        54 3 5 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1406 ordered_query1602
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 23 66 20
        54 3 8 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4110 ordered_query4442
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 66 23 20
        36 2 7 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4153 ordered_query1561
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0216 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1191_1610 :
    rowColumnCheck integerGrams directData pair1191 1610 = true := by
  apply row_decoded_column integerGrams directData pair1191 pair1610
    1610 pair_query1610.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair1610
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1191 pair1610
      20 61 30 65 0
      0 0 0 0
      pair_query1191.permutations pair_query1610.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1191 pair1610
        1191 1610 18 2 5 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1191 pair_query1610
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 30 65 61
        38 2 21 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1370 ordered_query4416
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0604 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 65 30 61
        52 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1405 ordered_query2071
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 30 65 20
        52 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4117 ordered_query4375
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 65 30 20
        38 2 7 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4152 ordered_query2030
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0220 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1191_1830 :
    rowColumnCheck integerGrams directData pair1191 1830 = true := by
  apply row_decoded_column integerGrams directData pair1191 pair1830
    1830 pair_query1830.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair1830
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1191 pair1830
      20 61 37 54 0
      0 0 0 0
      pair_query1191.permutations pair_query1830.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1191 pair1830
        1191 1830 18 2 5 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1191 pair_query1830
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 37 54 61
        7 3 2 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1377 ordered_query3679
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 54 37 61
        21 2 5 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1394 ordered_query2540
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 37 54 20
        21 2 25 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4124 ordered_query3638
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0714 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 54 37 20
        7 3 16 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4141 ordered_query2499
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0295 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1191_2005 :
    rowColumnCheck integerGrams directData pair1191 2005 = true := by
  apply row_decoded_column integerGrams directData pair1191 pair2005
    2005 pair_query2005.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair2005
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1191 pair2005
      20 61 44 47 0
      0 0 0 0
      pair_query1191.permutations pair_query2005.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1191 pair2005
        1191 2005 18 2 5 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1191 pair_query2005
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 44 47 61
        5 2 5 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1384 ordered_query3210
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 47 44 61
        23 3 2 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1387 ordered_query3009
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 44 47 20
        23 3 16 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4131 ordered_query3169
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 47 44 20
        5 2 25 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4134 ordered_query2968
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0714 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1191_2036 :
    rowColumnCheck integerGrams directData pair1191 2036 = true := by
  apply row_decoded_column integerGrams directData pair1191 pair2036
    2036 pair_query2036.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair2036
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1191 pair2036
      20 61 45 56 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1191.permutations pair_query2036.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1191 pair2036
        1191 2036 18 2 5 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1191 pair_query2036
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 45 56 61
        37 3 6 15 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1385 ordered_query3813
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 56 45 61
        55 3 5 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1396 ordered_query3076
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 45 56 20
        55 3 16 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4132 ordered_query3772
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 56 45 20
        37 3 16 12 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4143 ordered_query3035
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0300 (by decide +kernel))
  · exact scalar063_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1191_2056 :
    rowColumnCheck integerGrams directData pair1191 2056 = true := by
  apply row_decoded_column integerGrams directData pair1191 pair2056
    2056 pair_query2056.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1191 pair2056
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1191 pair2056
      20 61 46 55 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1191.permutations pair_query2056.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1191 pair2056
        1191 2056 18 2 5 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1191 pair_query2056
        holo_map018 holo_dim2 holo_nums2
        entry_holo2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 46 55 61
        39 3 5 15 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1386 ordered_query3746
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 55 46 61
        53 3 6 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1395 ordered_query3143
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 46 55 20
        53 3 16 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4133 ordered_query3705
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 55 46 20
        39 3 16 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4142 ordered_query3102
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0301 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1192_0790 :
    rowColumnCheck integerGrams directData pair1192 790 = true := by
  apply row_decoded_column integerGrams directData pair1192 pair0790
    790 pair_query0790.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1192 pair0790
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1192 pair0790
      20 62 12 64 0
      0 0 0 0
      pair_query1192.permutations pair_query0790.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1192 pair0790
        1192 790 82 3 4 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1192 pair_query0790
        holo_map082 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 12 64 62
        70 2 18 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1352 ordered_query4350
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0520 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 64 12 62
        20 2 5 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1404 ordered_query0866
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 12 64 20
        20 2 18 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4166 ordered_query4308
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 64 12 20
        70 2 7 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4218 ordered_query0824
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0205 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1192_0999 :
    rowColumnCheck integerGrams directData pair1192 999 = true := by
  apply row_decoded_column integerGrams directData pair1192 pair0999
    999 pair_query0999.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1192 pair0999
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1192 pair0999
      20 62 16 63 0
      0 0 0 0
      pair_query1192.permutations pair_query0999.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1192 pair0999
        1192 999 82 3 4 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1192 pair_query0999
        holo_map082 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 16 63 62
        4 1 14 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1356 ordered_query4283
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 63 16 62
        86 3 3 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1403 ordered_query1134
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 16 63 20
        86 3 8 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4170 ordered_query4241
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 63 16 20
        4 1 29 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4217 ordered_query1092
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1192_1192 :
    rowColumnCheck integerGrams directData pair1192 1192 = true := by
  apply row_decoded_column integerGrams directData pair1192 pair1192
    1192 pair_query1192.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1192 pair1192
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1192 pair1192
      20 62 20 62 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1192.permutations pair_query1192.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1192 pair1192
        1192 1192 82 3 4 4 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1192 pair_query1192
        holo_map082 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 62 62
        0 0 20 62 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 62 20 62
        82 3 4 4 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1402 ordered_query1402
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 20 62 20
        82 3 9 9 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4174 ordered_query4174
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 20 20
        0 0 62 20 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4216 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4174 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1192_1237 :
    rowColumnCheck integerGrams directData pair1192 1237 = true := by
  apply row_decoded_column integerGrams directData pair1192 pair1237
    1237 pair_query1237.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1192 pair1237
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1192 pair1237
      20 62 21 61 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1192.permutations pair_query1237.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1192 pair1237
        1192 1237 82 3 4 3 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1192 pair_query1237
        holo_map082 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 21 61 62
        64 1 34 39 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1361 ordered_query4149
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 61 21 62
        18 2 5 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1401 ordered_query1469
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 21 61 20
        18 2 15 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4175 ordered_query4107
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 61 21 20
        64 1 29 24 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4215 ordered_query1427
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1184 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1192_1278 :
    rowColumnCheck integerGrams directData pair1192 1278 = true := by
  apply row_decoded_column integerGrams directData pair1192 pair1278
    1278 pair_query1278.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1192 pair1278
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1192 pair1278
      20 62 22 57 0
      0 0 0 0
      pair_query1192.permutations pair_query1278.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1192 pair1278
        1192 1278 82 3 4 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1192 pair_query1278
        holo_map082 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 22 57 62
        68 1 24 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1362 ordered_query3881
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0969 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 57 22 62
        22 3 2 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1397 ordered_query1536
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 22 57 20
        22 3 9 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4176 ordered_query3839
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 57 22 20
        68 1 19 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4211 ordered_query1494
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0794 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1192_1574 :
    rowColumnCheck integerGrams directData pair1192 1574 = true := by
  apply row_decoded_column integerGrams directData pair1192 pair1574
    1574 pair_query1574.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1192 pair1574
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1192 pair1574
      20 62 29 66 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1192.permutations pair_query1574.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1192 pair1574
        1192 1574 82 3 4 5 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1192 pair_query1574
        holo_map082 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 29 66 62
        100 2 26 16 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1369 ordered_query4484
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0744 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 66 29 62
        54 3 5 4 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1406 ordered_query2005
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 29 66 20
        54 3 9 13 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4183 ordered_query4442
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 66 29 20
        100 2 7 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4220 ordered_query1963
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0219 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1192_1811 :
    rowColumnCheck integerGrams directData pair1192 1811 = true := by
  apply row_decoded_column integerGrams directData pair1192 pair1811
    1811 pair_query1811.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1192 pair1811
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1192 pair1811
      20 62 36 65 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1192.permutations pair_query1811.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1192 pair1811
        1192 1811 82 3 4 6 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1192 pair_query1811
        holo_map082 holo_dim3 holo_nums3
        entry_holo3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 36 65 62
        102 2 22 16 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1376 ordered_query4417
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0632 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 65 36 62
        52 3 6 4 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1405 ordered_query2474
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 36 65 20
        52 3 9 12 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4190 ordered_query4375
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 65 36 20
        102 2 7 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4219 ordered_query2432
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0223 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1192_1989 :
    rowColumnCheck integerGrams directData pair1192 1989 = true := by
  apply row_decoded_column integerGrams directData pair1192 pair1989
    1989 pair_query1989.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1192 pair1989
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1192 pair1989
      20 62 43 54 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1192.permutations pair_query1989.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1192 pair1989
        1192 1989 82 3 4 8 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1192 pair_query1989
        holo_map082 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 43 54 62
        71 3 3 15 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1383 ordered_query3680
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 54 43 62
        21 2 5 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1394 ordered_query2943
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 43 54 20
        21 2 26 14 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4197 ordered_query3638
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0742 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 54 43 20
        71 3 16 10 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4208 ordered_query2901
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1192_2011 :
    rowColumnCheck integerGrams directData pair1192 2011 = true := by
  apply row_decoded_column integerGrams directData pair1192 pair2011
    2011 pair_query2011.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1192 pair2011
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1192 pair2011
      20 62 44 53 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1192.permutations pair_query2011.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1192 pair2011
        1192 2011 82 3 4 7 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1192 pair_query2011
        holo_map082 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 44 53 62
        5 2 5 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1384 ordered_query3613
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 53 44 62
        87 3 3 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1393 ordered_query3010
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 44 53 20
        87 3 16 10 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4198 ordered_query3571
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 53 44 20
        5 2 26 14 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4207 ordered_query2968
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0742 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1193_0564 :
    rowColumnCheck integerGrams directData pair1193 564 = true := by
  apply row_decoded_column integerGrams directData pair1193 pair0564
    564 pair_query0564.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1193 pair0564
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1193 pair0564
      20 63 8 64 0
      0 0 0 0
      pair_query1193.permutations pair_query0564.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1193 pair0564
        1193 564 86 3 3 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1193 pair_query0564
        holo_map086 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 8 64 63
        66 2 19 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1348 ordered_query4351
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0548 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 64 8 63
        20 2 5 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1404 ordered_query0599
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 8 64 20
        20 2 19 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4229 ordered_query4308
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 64 8 20
        66 2 7 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4285 ordered_query0556
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0204 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1193_0998 :
    rowColumnCheck integerGrams directData pair1193 998 = true := by
  apply row_decoded_column integerGrams directData pair1193 pair0998
    998 pair_query0998.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1193 pair0998
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1193 pair0998
      20 63 16 62 0
      0 0 0 0
      pair_query1193.permutations pair_query0998.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1193 pair0998
        1193 998 86 3 3 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1193 pair_query0998
        holo_map086 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 16 62 63
        4 1 14 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1356 ordered_query4217
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 62 16 63
        82 3 4 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1402 ordered_query1135
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 16 62 20
        82 3 8 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4237 ordered_query4174
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 62 16 20
        4 1 39 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4283 ordered_query1092
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1564 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1193_1193 :
    rowColumnCheck integerGrams directData pair1193 1193 = true := by
  apply row_decoded_column integerGrams directData pair1193 pair1193
    1193 pair_query1193.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1193 pair1193
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1193 pair1193
      20 63 20 63 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1193.permutations pair_query1193.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1193 pair1193
        1193 1193 86 3 3 3 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1193 pair_query1193
        holo_map086 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 63 63
        0 0 20 63 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1403 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 63 20 63
        86 3 3 3 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1403 ordered_query1403
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 20 63 20
        86 3 10 10 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4241 ordered_query4241
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 20 20
        0 0 63 20 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4284 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4241 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1193_1233 :
    rowColumnCheck integerGrams directData pair1193 1233 = true := by
  apply row_decoded_column integerGrams directData pair1193 pair1233
    1233 pair_query1233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1193 pair1233
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1193 pair1233
      20 63 21 57 0
      0 0 0 0
      pair_query1193.permutations pair_query1233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1193 pair1233
        1193 1233 86 3 3 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1193 pair_query1233
        holo_map086 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 21 57 63
        64 1 34 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1361 ordered_query3882
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 57 21 63
        22 3 2 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1397 ordered_query1470
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 21 57 20
        22 3 10 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4242 ordered_query3839
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 57 21 20
        64 1 19 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4278 ordered_query1427
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0784 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1193_1282 :
    rowColumnCheck integerGrams directData pair1193 1282 = true := by
  apply row_decoded_column integerGrams directData pair1193 pair1282
    1282 pair_query1282.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1193 pair1282
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1193 pair1282
      20 63 22 61 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1193.permutations pair_query1282.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1193 pair1282
        1193 1282 86 3 3 4 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1193 pair_query1282
        holo_map086 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 22 61 63
        68 1 24 29 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1362 ordered_query4150
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0989 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 61 22 63
        18 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1401 ordered_query1537
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 22 61 20
        18 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4243 ordered_query4107
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 61 22 20
        68 1 39 34 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4282 ordered_query1494
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1594 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1193_1536 :
    rowColumnCheck integerGrams directData pair1193 1536 = true := by
  apply row_decoded_column integerGrams directData pair1193 pair1536
    1536 pair_query1536.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1193 pair1536
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1193 pair1536
      20 63 28 66 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1193.permutations pair_query1536.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1193 pair1536
        1193 1536 86 3 3 5 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1193 pair_query1536
        holo_map086 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 28 66 63
        96 2 27 16 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1368 ordered_query4485
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0772 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 66 28 63
        54 3 5 3 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1406 ordered_query1939
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 28 66 20
        54 3 10 13 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4249 ordered_query4442
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 66 28 20
        96 2 7 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4287 ordered_query1896
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0218 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1193_1780 :
    rowColumnCheck integerGrams directData pair1193 1780 = true := by
  apply row_decoded_column integerGrams directData pair1193 pair1780
    1780 pair_query1780.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1193 pair1780
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1193 pair1780
      20 63 35 65 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1193.permutations pair_query1780.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1193 pair1780
        1193 1780 86 3 3 6 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1193 pair_query1780
        holo_map086 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 35 65 63
        98 2 23 16 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1375 ordered_query4418
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0660 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 65 35 63
        52 3 6 3 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1405 ordered_query2408
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 35 65 20
        52 3 10 12 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4256 ordered_query4375
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 65 35 20
        98 2 7 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4286 ordered_query2365
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0222 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1193_1965 :
    rowColumnCheck integerGrams directData pair1193 1965 = true := by
  apply row_decoded_column integerGrams directData pair1193 pair1965
    1965 pair_query1965.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1193 pair1965
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1193 pair1965
      20 63 42 54 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1193.permutations pair_query1965.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1193 pair1965
        1193 1965 86 3 3 8 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1193 pair_query1965
        holo_map086 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 42 54 63
        67 3 4 15 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1382 ordered_query3681
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 54 42 63
        21 2 5 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1394 ordered_query2877
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 42 54 20
        21 2 27 14 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4263 ordered_query3638
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0770 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 54 42 20
        67 3 16 9 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4275 ordered_query2834
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0297 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1193_2010 :
    rowColumnCheck integerGrams directData pair1193 2010 = true := by
  apply row_decoded_column integerGrams directData pair1193 pair2010
    2010 pair_query2010.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1193 pair2010
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1193 pair2010
      20 63 44 52 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1193.permutations pair_query2010.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1193 pair2010
        1193 2010 86 3 3 7 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1193 pair_query2010
        holo_map086 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 44 52 63
        5 2 5 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1384 ordered_query3547
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 52 44 63
        83 3 4 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1392 ordered_query3011
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 44 52 20
        83 3 16 9 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4265 ordered_query3504
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 52 44 20
        5 2 27 14 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4273 ordered_query2968
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0770 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1194_0061 :
    rowColumnCheck integerGrams directData pair1194 61 = true := by
  apply row_decoded_column integerGrams directData pair1194 pair0061
    61 pair_query0061.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1194 pair0061
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1194 pair0061
      20 64 0 61 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1194.permutations pair_query0061.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1194 pair0061
        1194 61 20 2 5 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1194 pair_query0061
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 0 61 64
        6 2 17 7 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1340 ordered_query4151
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0483 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 61 0 64
        18 2 5 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1401 ordered_query0064
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 0 61 20
        18 2 17 14 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query4288 ordered_query4107
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0490 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 61 0 20
        6 2 16 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query4349 ordered_query0020
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0448 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1194_0315 :
    rowColumnCheck integerGrams directData pair1194 315 = true := by
  apply row_decoded_column integerGrams directData pair1194 pair0315
    315 pair_query0315.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1194 pair0315
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1194 pair0315
      20 64 4 57 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1194.permutations pair_query0315.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1194 pair0315
        1194 315 20 2 5 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1194 pair_query0315
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 57 64
        2 1 14 9 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1344 ordered_query3883
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 57 4 64
        22 3 2 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1397 ordered_query0332
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 4 57 20
        22 3 11 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query4292 ordered_query3839
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 57 4 20
        2 1 19 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query4345 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0764 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1194_0378 :
    rowColumnCheck integerGrams directData pair1194 378 = true := by
  apply row_decoded_column integerGrams directData pair1194 pair0378
    378 pair_query0378.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1194 pair0378
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1194 pair0378
      20 64 5 58 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1194.permutations pair_query0378.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1194 pair0378
        1194 378 20 2 5 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1194 pair_query0378
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 5 58 64
        10 2 11 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1345 ordered_query3950
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 58 5 64
        30 4 2 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1398 ordered_query0399
        mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 5 58 20
        30 4 5 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4293 ordered_query3906
        mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 58 5 20
        10 2 16 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4346 ordered_query0355
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0450 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1194_0440 :
    rowColumnCheck integerGrams directData pair1194 440 = true := by
  apply row_decoded_column integerGrams directData pair1194 pair0440
    440 pair_query0440.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1194 pair0440
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1194 pair0440
      20 64 6 59 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1194.permutations pair_query0440.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1194 pair0440
        1194 440 20 2 5 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1194 pair_query0440
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 6 59 64
        138 2 11 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1346 ordered_query4017
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 59 6 64
        158 4 2 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1399 ordered_query0466
        mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 6 59 20
        158 4 5 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4294 ordered_query3973
        mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 59 6 20
        138 2 16 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4347 ordered_query0422
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0450 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1194_0501 :
    rowColumnCheck integerGrams directData pair1194 501 = true := by
  apply row_decoded_column integerGrams directData pair1194 pair0501
    501 pair_query0501.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1194 pair0501
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1194 pair0501
      20 64 7 60 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1194.permutations pair_query0501.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1194 pair0501
        1194 501 20 2 5 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1194 pair_query0501
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 7 60 64
        130 2 11 7 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1347 ordered_query4084
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 60 7 64
        150 4 2 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1400 ordered_query0533
        mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 7 60 20
        150 4 5 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4295 ordered_query4040
        mixed_map150 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 60 7 20
        130 2 16 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4348 ordered_query0489
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0450 (by decide +kernel))
  · exact scalar063_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1194_0563 :
    rowColumnCheck integerGrams directData pair1194 563 = true := by
  apply row_decoded_column integerGrams directData pair1194 pair0563
    563 pair_query0563.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1194 pair0563
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1194 pair0563
      20 64 8 63 0
      0 0 0 0
      pair_query1194.permutations pair_query0563.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1194 pair0563
        1194 563 20 2 5 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1194 pair_query0563
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 8 63 64
        66 2 19 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1348 ordered_query4285
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0539 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 63 8 64
        86 3 3 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1403 ordered_query0600
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 8 63 20
        86 3 11 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4296 ordered_query4241
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 63 8 20
        66 2 16 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4351 ordered_query0556
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0456 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1194_0788 :
    rowColumnCheck integerGrams directData pair1194 788 = true := by
  apply row_decoded_column integerGrams directData pair1194 pair0788
    788 pair_query0788.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1194 pair0788
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1194 pair0788
      20 64 12 62 0
      0 0 0 0
      pair_query1194.permutations pair_query0788.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1194 pair0788
        1194 788 20 2 5 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1194 pair_query0788
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 12 62 64
        70 2 18 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1352 ordered_query4218
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0511 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 62 12 64
        82 3 4 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1402 ordered_query0868
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 12 62 20
        82 3 11 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4300 ordered_query4174
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 62 12 20
        70 2 16 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4350 ordered_query0824
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0457 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1194_1194 :
    rowColumnCheck integerGrams directData pair1194 1194 = true := by
  apply row_decoded_column integerGrams directData pair1194 pair1194
    1194 pair_query1194.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1194 pair1194
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1194 pair1194
      20 64 20 64 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1194.permutations pair_query1194.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1194 pair1194
        1194 1194 20 2 5 5 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1194 pair_query1194
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 64 64
        0 0 20 64 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query4352
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1404 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 64 20 64
        20 2 5 5 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1404 ordered_query1404
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 20 64 20
        20 2 14 14 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query4308 ordered_query4308
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 64 20 20
        0 0 64 20 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query4352 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4308 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1194_1496 :
    rowColumnCheck integerGrams directData pair1194 1496 = true := by
  apply row_decoded_column integerGrams directData pair1194 pair1496
    1496 pair_query1496.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1194 pair1496
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1194 pair1496
      20 64 27 65 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1194.permutations pair_query1496.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1194 pair1496
        1194 1496 20 2 5 6 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1194 pair_query1496
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 65 64
        32 1 34 29 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1367 ordered_query4419
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 65 27 64
        52 3 6 5 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1405 ordered_query1873
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 27 65 20
        52 3 13 12 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4315 ordered_query4375
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 65 27 20
        32 1 39 24 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4353 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1584 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1194_1749 :
    rowColumnCheck integerGrams directData pair1194 1749 = true := by
  apply row_decoded_column integerGrams directData pair1194 pair1749
    1749 pair_query1749.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1194 pair1749
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1194 pair1749
      20 64 34 66 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1194.permutations pair_query1749.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1194 pair1749
        1194 1749 20 2 5 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1194 pair_query1749
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 34 66 64
        34 1 24 39 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1374 ordered_query4486
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0999 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 66 34 64
        54 3 5 6 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1406 ordered_query2342
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 34 66 20
        54 3 12 13 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4322 ordered_query4442
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 66 34 20
        34 1 29 34 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4354 ordered_query2298
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1194 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1194_1827 :
    rowColumnCheck integerGrams directData pair1194 1827 = true := by
  apply row_decoded_column integerGrams directData pair1194 pair1827
    1827 pair_query1827.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1194 pair1827
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1194 pair1827
      20 64 37 51 0
      0 0 0 0
      pair_query1194.permutations pair_query1827.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1194 pair1827
        1194 1827 20 2 5 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1194 pair_query1827
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 37 51 64
        7 3 2 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1377 ordered_query3481
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 51 37 64
        19 2 5 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1391 ordered_query2543
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 37 51 20
        19 2 25 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4325 ordered_query3437
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0714 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 51 37 20
        7 3 17 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4339 ordered_query2499
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0313 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1194_1933 :
    rowColumnCheck integerGrams directData pair1194 1933 = true := by
  apply row_decoded_column integerGrams directData pair1194 pair1933
    1933 pair_query1933.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1194 pair1933
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1194 pair1933
      20 64 41 47 0
      0 0 0 0
      pair_query1194.permutations pair_query1933.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1194 pair1933
        1194 1933 20 2 5 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1194 pair_query1933
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 41 47 64
        3 2 5 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1381 ordered_query3213
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 47 41 64
        23 3 2 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1387 ordered_query2811
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 41 47 20
        23 3 17 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4329 ordered_query3169
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 47 41 20
        3 2 25 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4335 ordered_query2767
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0714 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1194_1964 :
    rowColumnCheck integerGrams directData pair1194 1964 = true := by
  apply row_decoded_column integerGrams directData pair1194 pair1964
    1964 pair_query1964.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1194 pair1964
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1194 pair1964
      20 64 42 53 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1194.permutations pair_query1964.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1194 pair1964
        1194 1964 20 2 5 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1194 pair_query1964
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 42 53 64
        67 3 4 14 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1382 ordered_query3615
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 53 42 64
        87 3 3 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1393 ordered_query2878
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 42 53 20
        87 3 17 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4330 ordered_query3571
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 53 42 20
        67 3 17 9 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4341 ordered_query2834
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0315 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1194_1987 :
    rowColumnCheck integerGrams directData pair1194 1987 = true := by
  apply row_decoded_column integerGrams directData pair1194 pair1987
    1987 pair_query1987.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1194 pair1987
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1194 pair1987
      20 64 43 52 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1194.permutations pair_query1987.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1194 pair1987
        1194 1987 20 2 5 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1194 pair_query1987
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 43 52 64
        71 3 3 14 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1383 ordered_query3548
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 52 43 64
        83 3 4 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1392 ordered_query2945
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 43 52 20
        83 3 17 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4331 ordered_query3504
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 52 43 20
        71 3 17 10 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4340 ordered_query2901
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0316 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1195_0324 :
    rowColumnCheck integerGrams directData pair1195 324 = true := by
  apply row_decoded_column integerGrams directData pair1195 pair0324
    324 pair_query0324.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1195 pair0324
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1195 pair0324
      20 65 4 66 0
      0 0 0 0
      pair_query1195.permutations pair_query0324.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1195 pair0324
        1195 324 52 3 6 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1195 pair_query0324
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 66 65
        2 1 14 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1344 ordered_query4487
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 66 4 65
        54 3 5 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1406 ordered_query0333
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 4 66 20
        54 3 11 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4359 ordered_query4442
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 66 4 20
        2 1 29 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4421 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1195_1195 :
    rowColumnCheck integerGrams directData pair1195 1195 = true := by
  apply row_decoded_column integerGrams directData pair1195 pair1195
    1195 pair_query1195.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1195 pair1195
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1195 pair1195
      20 65 20 65 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1195.permutations pair_query1195.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1195 pair1195
        1195 1195 52 3 6 6 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1195 pair_query1195
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 65 65
        0 0 20 65 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1405 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 65 20 65
        52 3 6 6 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1405 ordered_query1405
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 20 65 20
        52 3 12 12 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4375 ordered_query4375
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 20 20
        0 0 65 20 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4420 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4375 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1195_1495 :
    rowColumnCheck integerGrams directData pair1195 1495 = true := by
  apply row_decoded_column integerGrams directData pair1195 pair1495
    1495 pair_query1495.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1195 pair1495
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1195 pair1495
      20 65 27 64 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1195.permutations pair_query1495.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1195 pair1495
        1195 1495 52 3 6 5 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1195 pair_query1495
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 64 65
        32 1 34 39 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1367 ordered_query4353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 64 27 65
        20 2 5 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1404 ordered_query1874
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 27 64 20
        20 2 15 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4382 ordered_query4308
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 64 27 20
        32 1 29 24 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4419 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1184 (by decide +kernel))
  · exact scalar036_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1195_1606 :
    rowColumnCheck integerGrams directData pair1195 1606 = true := by
  apply row_decoded_column integerGrams directData pair1195 pair1606
    1606 pair_query1606.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1195 pair1606
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1195 pair1606
      20 65 30 61 0
      0 0 0 0
      pair_query1195.permutations pair_query1606.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1195 pair1606
        1195 1606 52 3 6 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1195 pair_query1606
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 30 61 65
        38 2 21 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1370 ordered_query4152
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 61 30 65
        18 2 5 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1401 ordered_query2075
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 30 61 20
        18 2 18 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4385 ordered_query4107
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 61 30 20
        38 2 16 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4416 ordered_query2030
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0472 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1195_1740 :
    rowColumnCheck integerGrams directData pair1195 1740 = true := by
  apply row_decoded_column integerGrams directData pair1195 pair1740
    1740 pair_query1740.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1195 pair1740
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1195 pair1740
      20 65 34 57 0
      0 0 0 0
      pair_query1195.permutations pair_query1740.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1195 pair1740
        1195 1740 52 3 6 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1195 pair_query1740
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 34 57 65
        34 1 24 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1374 ordered_query3884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0969 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 57 34 65
        22 3 2 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1397 ordered_query2343
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 34 57 20
        22 3 12 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4389 ordered_query3839
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 57 34 20
        34 1 19 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4412 ordered_query2298
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0794 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1195_1778 :
    rowColumnCheck integerGrams directData pair1195 1778 = true := by
  apply row_decoded_column integerGrams directData pair1195 pair1778
    1778 pair_query1778.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1195 pair1778
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1195 pair1778
      20 65 35 63 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1195.permutations pair_query1778.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1195 pair1778
        1195 1778 52 3 6 3 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1195 pair_query1778
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 35 63 65
        98 2 23 7 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1375 ordered_query4286
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0651 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 63 35 65
        86 3 3 6 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1403 ordered_query2410
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 35 63 20
        86 3 12 10 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4390 ordered_query4241
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 63 35 20
        98 2 16 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4418 ordered_query2365
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0474 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1195_1808 :
    rowColumnCheck integerGrams directData pair1195 1808 = true := by
  apply row_decoded_column integerGrams directData pair1195 pair1808
    1808 pair_query1808.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1195 pair1808
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1195 pair1808
      20 65 36 62 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1195.permutations pair_query1808.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1195 pair1808
        1195 1808 52 3 6 4 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1195 pair_query1808
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 36 62 65
        102 2 22 7 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1376 ordered_query4219
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0623 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 62 36 65
        82 3 4 6 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1402 ordered_query2477
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 36 62 20
        82 3 12 9 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4391 ordered_query4174
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 62 36 20
        102 2 16 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4417 ordered_query2432
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0475 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1195_1942 :
    rowColumnCheck integerGrams directData pair1195 1942 = true := by
  apply row_decoded_column integerGrams directData pair1195 pair1942
    1942 pair_query1942.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1195 pair1942
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1195 pair1942
      20 65 41 56 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1195.permutations pair_query1942.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1195 pair1942
        1195 1942 52 3 6 8 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1195 pair_query1942
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 41 56 65
        3 2 5 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1381 ordered_query3817
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 56 41 65
        55 3 5 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1396 ordered_query2812
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 41 56 20
        55 3 17 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4396 ordered_query3772
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 56 41 20
        3 2 26 14 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4411 ordered_query2767
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0742 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1195_2052 :
    rowColumnCheck integerGrams directData pair1195 2052 = true := by
  apply row_decoded_column integerGrams directData pair1195 pair2052
    2052 pair_query2052.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1195 pair2052
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1195 pair2052
      20 65 46 51 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1195.permutations pair_query2052.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1195 pair2052
        1195 2052 52 3 6 7 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1195 pair_query2052
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 46 51 65
        39 3 5 14 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1386 ordered_query3482
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 51 46 65
        19 2 5 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1391 ordered_query3147
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 46 51 20
        19 2 26 14 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4401 ordered_query3437
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0742 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 51 46 20
        39 3 17 13 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4406 ordered_query3102
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0319 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1196_0323 :
    rowColumnCheck integerGrams directData pair1196 323 = true := by
  apply row_decoded_column integerGrams directData pair1196 pair0323
    323 pair_query0323.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1196 pair0323
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1196 pair0323
      20 66 4 65 0
      0 0 0 0
      pair_query1196.permutations pair_query0323.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1196 pair0323
        1196 323 54 3 5 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1196 pair_query0323
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 65 66
        2 1 14 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1344 ordered_query4421
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 65 4 66
        52 3 6 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1405 ordered_query0334
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 4 65 20
        52 3 11 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4426 ordered_query4375
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 65 4 20
        2 1 39 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4487 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1564 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1196_1196 :
    rowColumnCheck integerGrams directData pair1196 1196 = true := by
  apply row_decoded_column integerGrams directData pair1196 pair1196
    1196 pair_query1196.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1196 pair1196
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1196 pair1196
      20 66 20 66 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1196.permutations pair_query1196.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1196 pair1196
        1196 1196 54 3 5 5 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1196 pair_query1196
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 66 66
        0 0 20 66 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query4488
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 66 20 66
        54 3 5 5 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1406 ordered_query1406
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 20 66 20
        54 3 13 13 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4442 ordered_query4442
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 66 20 20
        0 0 66 20 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4488 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4442 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1196_1326 :
    rowColumnCheck integerGrams directData pair1196 1326 = true := by
  apply row_decoded_column integerGrams directData pair1196 pair1326
    1326 pair_query1326.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1196 pair1326
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1196 pair1326
      20 66 23 61 0
      0 0 0 0
      pair_query1196.permutations pair_query1326.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1196 pair1326
        1196 1326 54 3 5 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1196 pair_query1326
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 23 61 66
        36 2 25 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1363 ordered_query4153
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0707 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 61 23 66
        18 2 5 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1401 ordered_query1607
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 23 61 20
        18 2 19 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4445 ordered_query4107
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 61 23 20
        36 2 16 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4483 ordered_query1561
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0468 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1196_1488 :
    rowColumnCheck integerGrams directData pair1196 1488 = true := by
  apply row_decoded_column integerGrams directData pair1196 pair1488
    1488 pair_query1488.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1196 pair1488
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1196 pair1488
      20 66 27 57 0
      0 0 0 0
      pair_query1196.permutations pair_query1488.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1196 pair1488
        1196 1488 54 3 5 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1196 pair_query1488
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 57 66
        32 1 34 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1367 ordered_query3885
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 57 27 66
        22 3 2 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1397 ordered_query1875
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 27 57 20
        22 3 13 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4449 ordered_query3839
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 57 27 20
        32 1 19 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4479 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0784 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1196_1533 :
    rowColumnCheck integerGrams directData pair1196 1533 = true := by
  apply row_decoded_column integerGrams directData pair1196 pair1533
    1533 pair_query1533.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1196 pair1533
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1196 pair1533
      20 66 28 63 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1196.permutations pair_query1533.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1196 pair1533
        1196 1533 54 3 5 3 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1196 pair_query1533
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 28 63 66
        96 2 27 7 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1368 ordered_query4287
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0763 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 63 28 66
        86 3 3 5 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1403 ordered_query1942
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 28 63 20
        86 3 13 10 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4450 ordered_query4241
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 63 28 20
        96 2 16 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4485 ordered_query1896
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0470 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1196_1570 :
    rowColumnCheck integerGrams directData pair1196 1570 = true := by
  apply row_decoded_column integerGrams directData pair1196 pair1570
    1570 pair_query1570.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1196 pair1570
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1196 pair1570
      20 66 29 62 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1196.permutations pair_query1570.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1196 pair1570
        1196 1570 54 3 5 4 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1196 pair_query1570
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 29 62 66
        100 2 26 7 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1369 ordered_query4220
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0735 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 62 29 66
        82 3 4 5 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1402 ordered_query2009
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 29 62 20
        82 3 13 9 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4451 ordered_query4174
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 62 29 20
        100 2 16 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4484 ordered_query1963
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0471 (by decide +kernel))
  · exact scalar056_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1196_1747 :
    rowColumnCheck integerGrams directData pair1196 1747 = true := by
  apply row_decoded_column integerGrams directData pair1196 pair1747
    1747 pair_query1747.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1196 pair1747
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1196 pair1747
      20 66 34 64 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1196.permutations pair_query1747.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1196 pair1747
        1196 1747 54 3 5 6 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1196 pair_query1747
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 34 64 66
        34 1 24 29 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1374 ordered_query4354
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0989 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 64 34 66
        20 2 5 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1404 ordered_query2344
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 34 64 20
        20 2 16 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4456 ordered_query4308
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0462 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 64 34 20
        34 1 39 34 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4486 ordered_query2298
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1594 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1196_1941 :
    rowColumnCheck integerGrams directData pair1196 1941 = true := by
  apply row_decoded_column integerGrams directData pair1196 pair1941
    1941 pair_query1941.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1196 pair1941
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1196 pair1941
      20 66 41 55 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1196.permutations pair_query1941.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1196 pair1941
        1196 1941 54 3 5 8 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1196 pair_query1941
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 41 55 66
        3 2 5 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1381 ordered_query3751
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 55 41 66
        53 3 6 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1395 ordered_query2813
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 41 55 20
        53 3 17 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4463 ordered_query3705
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 55 41 20
        3 2 27 14 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4477 ordered_query2767
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0770 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1196_2031 :
    rowColumnCheck integerGrams directData pair1196 2031 = true := by
  apply row_decoded_column integerGrams directData pair1196 pair2031
    2031 pair_query2031.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1196 pair2031
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1196 pair2031
      20 66 45 51 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1196.permutations pair_query2031.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1196 pair2031
        1196 2031 54 3 5 7 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1196 pair_query2031
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 45 51 66
        37 3 6 14 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1385 ordered_query3483
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 51 45 66
        19 2 5 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1391 ordered_query3081
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 45 51 20
        19 2 27 14 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4467 ordered_query3437
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0770 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 51 45 20
        37 3 17 12 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4473 ordered_query3035
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0318 (by decide +kernel))
  · exact scalar056_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
