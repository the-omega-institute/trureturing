/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch002
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch002.coefficient_0308_0937
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Entries016Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Entries028Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.MapsAndSupport041
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Pairs044Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Pairs045Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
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

theorem coefficient_0308_0937 :
    rowColumnCheck integerGrams directData pair0308 937 = true := by
  apply row_decoded_column integerGrams directData pair0308 pair0937
    937 pair_query0937.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0308 pair0937
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0308 pair0937
      4 50 15 52 0
      0 0 0 0
      pair_query0308.permutations pair_query0937.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0308 pair0937
        308 937 149 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0308 pair_query0937
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 15 52 50
        196 2 20 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0283 ordered_query3534
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 52 15 50
        81 2 9 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0320 ordered_query1055
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 15 52 4
        81 2 13 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3365 ordered_query3488
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 52 15 4
        196 2 6 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3402 ordered_query1009
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0308_1921 :
    rowColumnCheck integerGrams directData pair0308 1921 = true := by
  apply row_decoded_column integerGrams directData pair0308 pair1921
    1921 pair_query1921.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0308 pair1921
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0308 pair1921
      4 50 40 61 0
      0 0 0 0
      pair_query0308.permutations pair_query1921.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0308 pair1921
        308 1921 149 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0308 pair_query1921
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 40 61 50
        133 3 1 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0308 ordered_query4137
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 40 50
        16 1 4 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query2730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 40 61 4
        16 1 23 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3390 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0934 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 61 40 4
        133 3 14 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3411 ordered_query2684
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0308_1946 :
    rowColumnCheck integerGrams directData pair0308 1946 = true := by
  apply row_decoded_column integerGrams directData pair0308 pair1946
    1946 pair_query1946.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0308 pair1946
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0308 pair1946
      4 50 41 60 0
      0 0 0 0
      pair_query0308.permutations pair_query1946.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0308 pair1946
        308 1946 149 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0308 pair_query1946
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 60 50
        1 1 4 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query4070
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 60 41 50
        148 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0328 ordered_query2797
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 41 60 4
        148 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3391 ordered_query4024
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 60 41 4
        1 1 23 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3410 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0934 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0309_0047 :
    rowColumnCheck integerGrams directData pair0309 47 = true := by
  apply row_decoded_column integerGrams directData pair0309 pair0047
    47 pair_query0047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair0047
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0309 pair0047
      4 51 0 47 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0309.permutations pair_query0047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0309 pair0047
        309 47 17 1 4 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0309 pair_query0047
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 47 51
        4 1 10 8 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0268 ordered_query3200
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 0 51
        21 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0315 ordered_query0051
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 0 47 4
        21 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query3417 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 47 0 4
        4 1 18 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query3464 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0720 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0309_0114 :
    rowColumnCheck integerGrams directData pair0309 114 = true := by
  apply row_decoded_column integerGrams directData pair0309 pair0114
    114 pair_query0114.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair0114
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0309 pair0114
      4 51 1 48 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0309.permutations pair_query0114.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0309 pair0114
        309 114 17 1 4 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0309 pair_query0114
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 1 48 51
        12 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0269 ordered_query3267
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 48 1 51
        29 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0316 ordered_query0118
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 1 48 4
        29 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3418 ordered_query3220
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 48 1 4
        12 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3465 ordered_query0071
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0309_0180 :
    rowColumnCheck integerGrams directData pair0309 180 = true := by
  apply row_decoded_column integerGrams directData pair0309 pair0180
    180 pair_query0180.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair0180
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0309 pair0180
      4 51 2 49 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0309.permutations pair_query0180.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0309 pair0180
        309 180 17 1 4 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0309 pair_query0180
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 2 49 51
        140 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0270 ordered_query3334
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 49 2 51
        157 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0317 ordered_query0185
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 2 49 4
        157 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3419 ordered_query3287
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 49 2 4
        140 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3466 ordered_query0138
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0309_0245 :
    rowColumnCheck integerGrams directData pair0309 245 = true := by
  apply row_decoded_column integerGrams directData pair0309 pair0245
    245 pair_query0245.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair0245
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0309 pair0245
      4 51 3 50 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0309.permutations pair_query0245.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0309 pair0245
        309 245 17 1 4 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0309 pair_query0245
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 3 50 51
        132 2 10 6 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0271 ordered_query3401
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 50 3 51
        149 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0318 ordered_query0252
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 3 50 4
        149 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3420 ordered_query3354
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 50 3 4
        132 2 15 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3467 ordered_query0205
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0421 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0309_0309 :
    rowColumnCheck integerGrams directData pair0309 309 = true := by
  apply row_decoded_column integerGrams directData pair0309 pair0309
    309 pair_query0309.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair0309
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0309 pair0309
      4 51 4 51 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0309.permutations pair_query0309.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0309 pair0309
        309 309 17 1 4 4 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0309 pair_query0309
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 51 51
        0 0 4 51 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query3468
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 4 51
        17 1 4 4 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query0319
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 4 51 4
        17 1 14 14 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query3421 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 51 4 4
        0 0 51 4 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query3468 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3421 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0309_0552 :
    rowColumnCheck integerGrams directData pair0309 552 = true := by
  apply row_decoded_column integerGrams directData pair0309 pair0552
    552 pair_query0552.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair0552
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0309 pair0552
      4 51 8 52 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0309.permutations pair_query0552.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0309 pair0552
        309 552 17 1 4 5 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0309 pair_query0552
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 52 51
        64 1 30 28 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0276 ordered_query3535
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 52 8 51
        81 2 9 8 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0320 ordered_query0587
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 8 52 4
        81 2 19 18 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3425 ordered_query3488
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 52 8 4
        64 1 38 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3469 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1540 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0309_0779 :
    rowColumnCheck integerGrams directData pair0309 779 = true := by
  apply row_decoded_column integerGrams directData pair0309 pair0779
    779 pair_query0779.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair0779
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0309 pair0779
      4 51 12 53 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0309.permutations pair_query0779.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0309 pair0779
        309 779 17 1 4 6 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0309 pair_query0779
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 53 51
        68 1 20 38 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0280 ordered_query3602
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0838 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 12 51
        85 2 8 9 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0321 ordered_query0855
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 12 53 4
        85 2 18 19 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query3429 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 53 12 4
        68 1 28 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query3470 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1150 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0309_0990 :
    rowColumnCheck integerGrams directData pair0309 990 = true := by
  apply row_decoded_column integerGrams directData pair0309 pair0990
    990 pair_query0990.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair0990
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0309 pair0990
      4 51 16 54 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0309.permutations pair_query0990.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0309 pair0990
        309 990 17 1 4 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0309 pair_query0990
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 16 54 51
        6 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0284 ordered_query3669
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 54 16 51
        23 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0322 ordered_query1123
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 16 54 4
        23 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3433 ordered_query3622
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 54 16 4
        6 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3471 ordered_query1076
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0309_1320 :
    rowColumnCheck integerGrams directData pair0309 1320 = true := by
  apply row_decoded_column integerGrams directData pair0309 pair1320
    1320 pair_query1320.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair1320
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0309 pair1320
      4 51 23 55 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0309.permutations pair_query1320.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0309 pair1320
        309 1320 17 1 4 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0309 pair_query1320
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 55 51
        38 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0291 ordered_query3736
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 55 23 51
        55 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0323 ordered_query1592
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 23 55 4
        55 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3440 ordered_query3689
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 55 23 4
        38 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3472 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0309_1601 :
    rowColumnCheck integerGrams directData pair0309 1601 = true := by
  apply row_decoded_column integerGrams directData pair0309 pair1601
    1601 pair_query1601.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair1601
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0309 pair1601
      4 51 30 56 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0309.permutations pair_query1601.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0309 pair1601
        309 1601 17 1 4 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0309 pair_query1601
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 30 56 51
        36 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0298 ordered_query3803
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 56 30 51
        53 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0324 ordered_query2061
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 30 56 4
        53 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query3447 ordered_query3756
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 56 30 4
        36 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query3473 ordered_query2014
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0309_1833 :
    rowColumnCheck integerGrams directData pair0309 1833 = true := by
  apply row_decoded_column integerGrams directData pair0309 pair1833
    1833 pair_query1833.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair1833
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0309 pair1833
      4 51 37 57 0
      0 0 0 0
      pair_query0309.permutations pair_query1833.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0309 pair1833
        309 1833 17 1 4 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0309 pair_query1833
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 57 51
        5 2 1 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0305 ordered_query3870
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 37 51
        20 2 1 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0325 ordered_query2530
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 37 57 4
        20 2 21 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3454 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 57 37 4
        5 2 21 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3474 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0309_1863 :
    rowColumnCheck integerGrams directData pair0309 1863 = true := by
  apply row_decoded_column integerGrams directData pair0309 pair1863
    1863 pair_query1863.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair1863
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0309 pair1863
      4 51 38 58 0
      0 0 0 0
      pair_query0309.permutations pair_query1863.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0309 pair1863
        309 1863 17 1 4 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0309 pair_query1863
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 38 58 51
        13 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0306 ordered_query3937
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 58 38 51
        28 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0326 ordered_query2597
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 38 58 4
        28 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3455 ordered_query3890
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 58 38 4
        13 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3475 ordered_query2550
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0309_1892 :
    rowColumnCheck integerGrams directData pair0309 1892 = true := by
  apply row_decoded_column integerGrams directData pair0309 pair1892
    1892 pair_query1892.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair1892
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0309 pair1892
      4 51 39 59 0
      0 0 0 0
      pair_query0309.permutations pair_query1892.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0309 pair1892
        309 1892 17 1 4 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0309 pair_query1892
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 39 59 51
        141 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0307 ordered_query4004
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 59 39 51
        156 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0327 ordered_query2664
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 39 59 4
        156 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3456 ordered_query3957
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 59 39 4
        141 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3476 ordered_query2617
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0309_1920 :
    rowColumnCheck integerGrams directData pair0309 1920 = true := by
  apply row_decoded_column integerGrams directData pair0309 pair1920
    1920 pair_query1920.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair1920
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0309 pair1920
      4 51 40 60 0
      0 0 0 0
      pair_query0309.permutations pair_query1920.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0309 pair1920
        309 1920 17 1 4 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0309 pair_query1920
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 40 60 51
        133 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0308 ordered_query4071
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 60 40 51
        148 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0328 ordered_query2731
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 40 60 4
        148 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3457 ordered_query4024
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 60 40 4
        133 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3477 ordered_query2684
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0309_1947 :
    rowColumnCheck integerGrams directData pair0309 1947 = true := by
  apply row_decoded_column integerGrams directData pair0309 pair1947
    1947 pair_query1947.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair1947
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0309 pair1947
      4 51 41 61 0
      0 0 0 0
      pair_query0309.permutations pair_query1947.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0309 pair1947
        309 1947 17 1 4 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0309 pair_query1947
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 61 51
        1 1 4 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query4138
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 41 51
        16 1 4 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query2798
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 41 61 4
        16 1 24 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3458 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0974 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 61 41 4
        1 1 24 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3478 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0974 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0309_1973 :
    rowColumnCheck integerGrams directData pair0309 1973 = true := by
  apply row_decoded_column integerGrams directData pair0309 pair1973
    1973 pair_query1973.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair1973
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0309 pair1973
      4 51 42 62 0
      0 0 0 0
      pair_query0309.permutations pair_query1973.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0309 pair1973
        309 1973 17 1 4 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0309 pair_query1973
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 42 62 51
        65 2 9 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0310 ordered_query4205
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 62 42 51
        80 2 9 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0330 ordered_query2865
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 42 62 4
        80 2 23 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3459 ordered_query4158
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0662 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 62 42 4
        65 2 23 18 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3479 ordered_query2818
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0662 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0309_1998 :
    rowColumnCheck integerGrams directData pair0309 1998 = true := by
  apply row_decoded_column integerGrams directData pair0309 pair1998
    1998 pair_query1998.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair1998
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0309 pair1998
      4 51 43 63 0
      0 0 0 0
      pair_query0309.permutations pair_query1998.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0309 pair1998
        309 1998 17 1 4 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0309 pair_query1998
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 63 51
        69 2 8 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0311 ordered_query4272
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 63 43 51
        84 2 8 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0331 ordered_query2932
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 43 63 4
        84 2 22 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3460 ordered_query4225
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 63 43 4
        69 2 22 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3480 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0309_2022 :
    rowColumnCheck integerGrams directData pair0309 2022 = true := by
  apply row_decoded_column integerGrams directData pair0309 pair2022
    2022 pair_query2022.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair2022
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0309 pair2022
      4 51 44 64 0
      0 0 0 0
      pair_query0309.permutations pair_query2022.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0309 pair2022
        309 2022 17 1 4 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0309 pair_query2022
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 44 64 51
        7 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0312 ordered_query4339
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 64 44 51
        22 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0332 ordered_query2999
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 44 64 4
        22 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3461 ordered_query4292
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 64 44 4
        7 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3481 ordered_query2952
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0309_2045 :
    rowColumnCheck integerGrams directData pair0309 2045 = true := by
  apply row_decoded_column integerGrams directData pair0309 pair2045
    2045 pair_query2045.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair2045
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0309 pair2045
      4 51 45 65 0
      0 0 0 0
      pair_query0309.permutations pair_query2045.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0309 pair2045
        309 2045 17 1 4 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0309 pair_query2045
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 45 65 51
        39 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0313 ordered_query4406
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 65 45 51
        54 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0333 ordered_query3066
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 45 65 4
        54 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3462 ordered_query4359
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 65 45 4
        39 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3482 ordered_query3019
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0309_2067 :
    rowColumnCheck integerGrams directData pair0309 2067 = true := by
  apply row_decoded_column integerGrams directData pair0309 pair2067
    2067 pair_query2067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0309 pair2067
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0309 pair2067
      4 51 46 66 0
      0 0 0 0
      pair_query0309.permutations pair_query2067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0309 pair2067
        309 2067 17 1 4 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0309 pair_query2067
        holo_map017 holo_dim1 holo_nums1
        entry_holo1_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 46 66 51
        37 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0314 ordered_query4473
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 66 46 51
        52 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0334 ordered_query3133
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 46 66 4
        52 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3463 ordered_query4426
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 66 46 4
        37 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3483 ordered_query3086
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0310_0053 :
    rowColumnCheck integerGrams directData pair0310 53 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair0053
    53 pair_query0053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair0053
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair0053
      4 52 0 53 0
      0 0 0 0
      pair_query0310.permutations pair_query0053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair0053
        310 53 81 2 9 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query0053
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 53 52
        4 1 10 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0268 ordered_query3603
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 0 52
        85 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0321 ordered_query0052
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 0 53 4
        85 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3484 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 53 0 4
        4 1 28 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3537 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1120 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0310_0310 :
    rowColumnCheck integerGrams directData pair0310 310 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair0310
    310 pair_query0310.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair0310
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair0310
      4 52 4 52 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0310.permutations pair_query0310.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair0310
        310 310 81 2 9 9 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query0310
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 52 52
        0 0 4 52 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query3536
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 52 4 52
        81 2 9 9 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0320 ordered_query0320
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 4 52 4
        81 2 18 18 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3488 ordered_query3488
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 52 4 4
        0 0 52 4 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3536 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3488 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0310_0551 :
    rowColumnCheck integerGrams directData pair0310 551 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair0551
    551 pair_query0551.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair0551
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair0551
      4 52 8 51 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0310.permutations pair_query0551.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair0551
        310 551 81 2 9 8 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query0551
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 51 52
        64 1 30 38 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0276 ordered_query3469
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 8 52
        17 1 4 5 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query0588
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 8 51 4
        17 1 15 14 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3492 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 51 8 4
        64 1 28 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3535 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1140 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0310_0773 :
    rowColumnCheck integerGrams directData pair0310 773 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair0773
    773 pair_query0773.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair0773
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair0773
      4 52 12 47 0
      0 0 0 0
      pair_query0310.permutations pair_query0773.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair0773
        310 773 81 2 9 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query0773
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 47 52
        68 1 20 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0280 ordered_query3201
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0808 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 12 52
        21 2 1 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0315 ordered_query0856
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 12 47 4
        21 2 18 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3496 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 47 12 4
        68 1 18 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3531 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0750 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0310_0828 :
    rowColumnCheck integerGrams directData pair0310 828 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair0828
    828 pair_query0828.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair0828
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair0828
      4 52 13 48 0
      0 0 0 0
      pair_query0310.permutations pair_query0828.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair0828
        310 828 81 2 9 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query0828
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 13 48 52
        76 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0281 ordered_query3268
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 48 13 52
        29 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0316 ordered_query0923
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 13 48 4
        29 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3497 ordered_query3220
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 48 13 4
        76 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3532 ordered_query0875
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0310_0882 :
    rowColumnCheck integerGrams directData pair0310 882 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair0882
    882 pair_query0882.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair0882
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair0882
      4 52 14 49 0
      0 0 0 0
      pair_query0310.permutations pair_query0882.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair0882
        310 882 81 2 9 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query0882
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 14 49 52
        204 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0282 ordered_query3335
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 49 14 52
        157 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0317 ordered_query0990
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 14 49 4
        157 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3498 ordered_query3287
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 49 14 4
        204 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3533 ordered_query0942
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0310_0935 :
    rowColumnCheck integerGrams directData pair0310 935 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair0935
    935 pair_query0935.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair0935
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair0935
      4 52 15 50 0
      0 0 0 0
      pair_query0310.permutations pair_query0935.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair0935
        310 935 81 2 9 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query0935
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 15 50 52
        196 2 20 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0283 ordered_query3402
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 50 15 52
        149 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0318 ordered_query1057
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 15 50 4
        149 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3499 ordered_query3354
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 50 15 4
        196 2 15 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3534 ordered_query1009
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0445 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0310_1275 :
    rowColumnCheck integerGrams directData pair0310 1275 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair1275
    1275 pair_query1275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair1275
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair1275
      4 52 22 54 0
      0 0 0 0
      pair_query0310.permutations pair_query1275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair1275
        310 1275 81 2 9 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query1275
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 22 54 52
        70 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0290 ordered_query3670
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 54 22 52
        23 3 0 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0322 ordered_query1526
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 22 54 4
        23 3 9 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3506 ordered_query3622
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 54 22 4
        70 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3538 ordered_query1478
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0310_1563 :
    rowColumnCheck integerGrams directData pair0310 1563 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair1563
    1563 pair_query1563.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair1563
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair1563
      4 52 29 55 0
      0 0 0 0
      pair_query0310.permutations pair_query1563.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair1563
        310 1563 81 2 9 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query1563
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 55 52
        102 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0297 ordered_query3737
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 55 29 52
        55 3 0 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0323 ordered_query1995
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 29 55 4
        55 3 9 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3513 ordered_query3689
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 55 29 4
        102 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3539 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0310_1802 :
    rowColumnCheck integerGrams directData pair0310 1802 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair1802
    1802 pair_query1802.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair1802
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair1802
      4 52 36 56 0
      0 0 0 0
      pair_query0310.permutations pair_query1802.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair1802
        310 1802 81 2 9 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query1802
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 36 56 52
        100 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0304 ordered_query3804
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 56 36 52
        53 3 0 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0324 ordered_query2464
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 36 56 4
        53 3 9 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3520 ordered_query3756
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 56 36 4
        100 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3540 ordered_query2416
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0310_1839 :
    rowColumnCheck integerGrams directData pair0310 1839 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair1839
    1839 pair_query1839.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair1839
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair1839
      4 52 37 63 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0310.permutations pair_query1839.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair1839
        310 1839 81 2 9 10 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query1839
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 63 52
        5 2 1 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0305 ordered_query4273
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 63 37 52
        84 2 8 24 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0331 ordered_query2531
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 37 63 4
        84 2 21 19 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3521 ordered_query4225
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 63 37 4
        5 2 22 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3547 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0310_1948 :
    rowColumnCheck integerGrams directData pair0310 1948 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair1948
    1948 pair_query1948.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair1948
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair1948
      4 52 41 62 0
      0 0 0 0
      pair_query0310.permutations pair_query1948.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair1948
        310 1948 81 2 9 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query1948
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 62 52
        1 1 4 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query4206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 62 41 52
        80 2 9 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0330 ordered_query2799
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 41 62 4
        80 2 22 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3525 ordered_query4158
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0634 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 62 41 4
        1 1 25 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3546 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1014 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0310_1972 :
    rowColumnCheck integerGrams directData pair0310 1972 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair1972
    1972 pair_query1972.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair1972
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair1972
      4 52 42 61 0
      0 0 0 0
      pair_query0310.permutations pair_query1972.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair1972
        310 1972 81 2 9 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query1972
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 42 61 52
        65 2 9 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0310 ordered_query4139
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 42 52
        16 1 4 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query2866
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 42 61 4
        16 1 25 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3526 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 61 42 4
        65 2 22 18 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3545 ordered_query2818
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0634 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0310_1992 :
    rowColumnCheck integerGrams directData pair0310 1992 = true := by
  apply row_decoded_column integerGrams directData pair0310 pair1992
    1992 pair_query1992.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0310 pair1992
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0310 pair1992
      4 52 43 57 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query0310.permutations pair_query1992.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0310 pair1992
        310 1992 81 2 9 11 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0310 pair_query1992
        holo_map081 holo_dim2 holo_nums2
        entry_holo2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 57 52
        69 2 8 24 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0311 ordered_query3871
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 43 52
        20 2 1 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0325 ordered_query2933
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 43 57 4
        20 2 22 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3527 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 57 43 4
        69 2 21 19 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3541 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
  · exact scalar030_01

theorem coefficient_0311_0052 :
    rowColumnCheck integerGrams directData pair0311 52 = true := by
  apply row_decoded_column integerGrams directData pair0311 pair0052
    52 pair_query0052.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair0052
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0311 pair0052
      4 53 0 52 0
      0 0 0 0
      pair_query0311.permutations pair_query0052.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0311 pair0052
        311 52 85 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0311 pair_query0052
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 52 53
        4 1 10 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0268 ordered_query3537
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0428 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 52 0 53
        81 2 9 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0320 ordered_query0053
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 0 52 4
        81 2 17 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3551 ordered_query3488
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 52 0 4
        4 1 38 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3603 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1520 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0311_0311 :
    rowColumnCheck integerGrams directData pair0311 311 = true := by
  apply row_decoded_column integerGrams directData pair0311 pair0311
    311 pair_query0311.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair0311
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0311 pair0311
      4 53 4 53 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0311.permutations pair_query0311.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0311 pair0311
        311 311 85 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0311 pair_query0311
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 53 53
        0 0 4 53 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query3604
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 4 53
        85 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0321 ordered_query0321
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 4 53 4
        85 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query3555 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 53 4 4
        0 0 53 4 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query3604 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3555 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0311_0547 :
    rowColumnCheck integerGrams directData pair0311 547 = true := by
  apply row_decoded_column integerGrams directData pair0311 pair0547
    547 pair_query0547.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair0547
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0311 pair0547
      4 53 8 47 0
      0 0 0 0
      pair_query0311.permutations pair_query0547.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0311 pair0547
        311 547 85 2 8 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0311 pair_query0547
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 47 53
        64 1 30 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0276 ordered_query3202
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 8 53
        21 2 1 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0315 ordered_query0589
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 8 47 4
        21 2 19 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3559 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 47 8 4
        64 1 18 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3598 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0740 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0311_0606 :
    rowColumnCheck integerGrams directData pair0311 606 = true := by
  apply row_decoded_column integerGrams directData pair0311 pair0606
    606 pair_query0606.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair0606
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0311 pair0606
      4 53 9 48 0
      0 0 0 0
      pair_query0311.permutations pair_query0606.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0311 pair0606
        311 606 85 2 8 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0311 pair_query0606
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 9 48 53
        72 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0277 ordered_query3269
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 48 9 53
        29 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0316 ordered_query0656
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 9 48 4
        29 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3560 ordered_query3220
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 48 9 4
        72 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3599 ordered_query0607
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0311_0664 :
    rowColumnCheck integerGrams directData pair0311 664 = true := by
  apply row_decoded_column integerGrams directData pair0311 pair0664
    664 pair_query0664.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair0664
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0311 pair0664
      4 53 10 49 0
      0 0 0 0
      pair_query0311.permutations pair_query0664.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0311 pair0664
        311 664 85 2 8 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0311 pair_query0664
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 10 49 53
        200 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0278 ordered_query3336
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 49 10 53
        157 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0317 ordered_query0723
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 10 49 4
        157 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3561 ordered_query3287
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 49 10 4
        200 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3600 ordered_query0674
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0311_0721 :
    rowColumnCheck integerGrams directData pair0311 721 = true := by
  apply row_decoded_column integerGrams directData pair0311 pair0721
    721 pair_query0721.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair0721
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0311 pair0721
      4 53 11 50 0
      0 0 0 0
      pair_query0311.permutations pair_query0721.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0311 pair0721
        311 721 85 2 8 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0311 pair_query0721
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 11 50 53
        192 2 24 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0279 ordered_query3403
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0678 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 50 11 53
        149 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0318 ordered_query0790
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 11 50 4
        149 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3562 ordered_query3354
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 50 11 4
        192 2 15 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3601 ordered_query0741
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0441 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0311_0777 :
    rowColumnCheck integerGrams directData pair0311 777 = true := by
  apply row_decoded_column integerGrams directData pair0311 pair0777
    777 pair_query0777.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair0777
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0311 pair0777
      4 53 12 51 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0311.permutations pair_query0777.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0311 pair0777
        311 777 85 2 8 9 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0311 pair_query0777
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 51 53
        68 1 20 28 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0280 ordered_query3470
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0828 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 12 53
        17 1 4 6 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query0857
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 12 51 4
        17 1 16 14 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3563 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0654 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 51 12 4
        68 1 38 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3602 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1550 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0311_1230 :
    rowColumnCheck integerGrams directData pair0311 1230 = true := by
  apply row_decoded_column integerGrams directData pair0311 pair1230
    1230 pair_query1230.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair1230
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0311 pair1230
      4 53 21 54 0
      0 0 0 0
      pair_query0311.permutations pair_query1230.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0311 pair1230
        311 1230 85 2 8 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0311 pair_query1230
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 21 54 53
        66 2 9 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0289 ordered_query3671
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 54 21 53
        23 3 0 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0322 ordered_query1460
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 21 54 4
        23 3 10 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3572 ordered_query3622
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 54 21 4
        66 2 6 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3605 ordered_query1411
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0186 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0311_1525 :
    rowColumnCheck integerGrams directData pair0311 1525 = true := by
  apply row_decoded_column integerGrams directData pair0311 pair1525
    1525 pair_query1525.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair1525
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0311 pair1525
      4 53 28 55 0
      0 0 0 0
      pair_query0311.permutations pair_query1525.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0311 pair1525
        311 1525 85 2 8 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0311 pair_query1525
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 55 53
        98 2 9 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0296 ordered_query3738
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 55 28 53
        55 3 0 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0323 ordered_query1929
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 28 55 4
        55 3 10 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3579 ordered_query3689
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 55 28 4
        98 2 6 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3606 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0186 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0311_1771 :
    rowColumnCheck integerGrams directData pair0311 1771 = true := by
  apply row_decoded_column integerGrams directData pair0311 pair1771
    1771 pair_query1771.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair1771
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0311 pair1771
      4 53 35 56 0
      0 0 0 0
      pair_query0311.permutations pair_query1771.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0311 pair1771
        311 1771 85 2 8 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0311 pair_query1771
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 35 56 53
        96 2 9 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0303 ordered_query3805
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 56 35 53
        53 3 0 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0324 ordered_query2398
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 35 56 4
        53 3 10 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3586 ordered_query3756
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 56 35 4
        96 2 6 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3607 ordered_query2349
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0186 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0311_1838 :
    rowColumnCheck integerGrams directData pair0311 1838 = true := by
  apply row_decoded_column integerGrams directData pair0311 pair1838
    1838 pair_query1838.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair1838
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0311 pair1838
      4 53 37 62 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0311.permutations pair_query1838.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0311 pair1838
        311 1838 85 2 8 10 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0311 pair_query1838
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 62 53
        5 2 1 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0305 ordered_query4207
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 62 37 53
        80 2 9 24 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0330 ordered_query2532
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 37 62 4
        80 2 21 18 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query3588 ordered_query4158
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0606 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 62 37 4
        5 2 23 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query3613 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
  · exact scalar047_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0311_1949 :
    rowColumnCheck integerGrams directData pair0311 1949 = true := by
  apply row_decoded_column integerGrams directData pair0311 pair1949
    1949 pair_query1949.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair1949
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0311 pair1949
      4 53 41 63 0
      0 0 0 0
      pair_query0311.permutations pair_query1949.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0311 pair1949
        311 1949 85 2 8 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0311 pair_query1949
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 63 53
        1 1 4 36 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query4274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 63 41 53
        84 2 8 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0331 ordered_query2800
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 41 63 4
        84 2 23 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3592 ordered_query4225
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 63 41 4
        1 1 26 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3614 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1054 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0311_1968 :
    rowColumnCheck integerGrams directData pair0311 1968 = true := by
  apply row_decoded_column integerGrams directData pair0311 pair1968
    1968 pair_query1968.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair1968
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0311 pair1968
      4 53 42 57 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0311.permutations pair_query1968.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0311 pair1968
        311 1968 85 2 8 11 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0311 pair_query1968
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 42 57 53
        65 2 9 24 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0310 ordered_query3872
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 42 53
        20 2 1 26 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0325 ordered_query2867
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 42 57 4
        20 2 23 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query3593 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 57 42 4
        65 2 21 18 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query3608 ordered_query2818
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0606 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_0311_1996 :
    rowColumnCheck integerGrams directData pair0311 1996 = true := by
  apply row_decoded_column integerGrams directData pair0311 pair1996
    1996 pair_query1996.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0311 pair1996
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0311 pair1996
      4 53 43 61 0
      0 0 0 0
      pair_query0311.permutations pair_query1996.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0311 pair1996
        311 1996 85 2 8 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0311 pair_query1996
        holo_map085 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 61 53
        69 2 8 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0311 ordered_query4140
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 43 53
        16 1 4 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query2934
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 43 61 4
        16 1 26 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3594 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 61 43 4
        69 2 23 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3612 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0312_0312 :
    rowColumnCheck integerGrams directData pair0312 312 = true := by
  apply row_decoded_column integerGrams directData pair0312 pair0312
    312 pair_query0312.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0312 pair0312
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0312 pair0312
      4 54 4 54 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0312.permutations pair_query0312.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0312 pair0312
        312 312 23 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0312 pair_query0312
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 54 54
        0 0 4 54 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 54 4 54
        23 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0322 ordered_query0322
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 4 54 4
        23 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3622 ordered_query3622
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 4 4
        0 0 54 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3672 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3622 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0312_0987 :
    rowColumnCheck integerGrams directData pair0312 987 = true := by
  apply row_decoded_column integerGrams directData pair0312 pair0987
    987 pair_query0987.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0312 pair0987
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0312 pair0987
      4 54 16 51 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0312.permutations pair_query0987.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0312 pair0987
        312 987 23 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0312 pair_query0987
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 16 51 54
        6 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0284 ordered_query3471
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 16 54
        17 1 4 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query1126
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 16 51 4
        17 1 17 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3634 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0694 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 51 16 4
        6 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3669 ordered_query1076
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0312_1177 :
    rowColumnCheck integerGrams directData pair0312 1177 = true := by
  apply row_decoded_column integerGrams directData pair0312 pair1177
    1177 pair_query1177.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0312 pair1177
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0312 pair1177
      4 54 20 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0312.permutations pair_query1177.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0312 pair1177
        312 1177 23 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0312 pair_query1177
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 47 54
        2 1 4 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query3203
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 20 54
        21 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0315 ordered_query1394
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 20 47 4
        21 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3638 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 47 20 4
        2 1 18 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3665 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0734 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0312_1229 :
    rowColumnCheck integerGrams directData pair0312 1229 = true := by
  apply row_decoded_column integerGrams directData pair0312 pair1229
    1229 pair_query1229.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0312 pair1229
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0312 pair1229
      4 54 21 53 0
      0 0 0 0
      pair_query0312.permutations pair_query1229.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0312 pair1229
        312 1229 23 3 0 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0312 pair_query1229
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 21 53 54
        66 2 9 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0289 ordered_query3605
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 21 54
        85 2 8 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0321 ordered_query1461
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 21 53 4
        85 2 14 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3639 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 53 21 4
        66 2 15 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3671 ordered_query1411
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0312_1273 :
    rowColumnCheck integerGrams directData pair0312 1273 = true := by
  apply row_decoded_column integerGrams directData pair0312 pair1273
    1273 pair_query1273.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0312 pair1273
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0312 pair1273
      4 54 22 52 0
      0 0 0 0
      pair_query0312.permutations pair_query1273.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0312 pair1273
        312 1273 23 3 0 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0312 pair_query1273
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 22 52 54
        70 2 8 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0290 ordered_query3538
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 52 22 54
        81 2 9 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0320 ordered_query1528
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 22 52 4
        81 2 14 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3640 ordered_query3488
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 52 22 4
        70 2 15 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3670 ordered_query1478
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0312_1487 :
    rowColumnCheck integerGrams directData pair0312 1487 = true := by
  apply row_decoded_column integerGrams directData pair0312 pair1487
    1487 pair_query1487.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0312 pair1487
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0312 pair1487
      4 54 27 56 0
      0 0 0 0
      pair_query0312.permutations pair_query1487.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0312 pair1487
        312 1487 23 3 0 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0312 pair_query1487
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 56 54
        34 1 4 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query3806
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0198 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 56 27 54
        53 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0324 ordered_query1863
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 27 56 4
        53 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3645 ordered_query3756
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 56 27 4
        34 1 28 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3674 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1134 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0312_1738 :
    rowColumnCheck integerGrams directData pair0312 1738 = true := by
  apply row_decoded_column integerGrams directData pair0312 pair1738
    1738 pair_query1738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0312 pair1738
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0312 pair1738
      4 54 34 55 0
      0 0 0 0
      pair_query0312.permutations pair_query1738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0312 pair1738
        312 1738 23 3 0 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0312 pair_query1738
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 55 54
        32 1 4 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query3739
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 55 34 54
        55 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0323 ordered_query2332
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 34 55 4
        55 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3652 ordered_query3689
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 55 34 4
        32 1 38 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3673 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1534 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0312_1950 :
    rowColumnCheck integerGrams directData pair0312 1950 = true := by
  apply row_decoded_column integerGrams directData pair0312 pair1950
    1950 pair_query1950.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0312 pair1950
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0312 pair1950
      4 54 41 64 0
      0 0 0 0
      pair_query0312.permutations pair_query1950.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0312 pair1950
        312 1950 23 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0312 pair_query1950
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 64 54
        1 1 4 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query4342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 64 41 54
        22 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0332 ordered_query2801
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 41 64 4
        22 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3659 ordered_query4292
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 64 41 4
        1 1 27 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3682 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1094 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0312_2019 :
    rowColumnCheck integerGrams directData pair0312 2019 = true := by
  apply row_decoded_column integerGrams directData pair0312 pair2019
    2019 pair_query2019.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0312 pair2019
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0312 pair2019
      4 54 44 61 0
      0 0 0 0
      pair_query0312.permutations pair_query2019.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0312 pair2019
        312 2019 23 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0312 pair_query2019
        holo_map023 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 44 61 54
        7 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0312 ordered_query4141
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 44 54
        16 1 4 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query3002
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 44 61 4
        16 1 27 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3662 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 61 44 4
        7 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3679 ordered_query2952
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0313_0313 :
    rowColumnCheck integerGrams directData pair0313 313 = true := by
  apply row_decoded_column integerGrams directData pair0313 pair0313
    313 pair_query0313.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0313 pair0313
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0313 pair0313
      4 55 4 55 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0313.permutations pair_query0313.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0313 pair0313
        313 313 55 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0313 pair_query0313
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 55 55
        0 0 4 55 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query3740
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 55 4 55
        55 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0323 ordered_query0323
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 4 55 4
        55 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3689 ordered_query3689
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 55 4 4
        0 0 55 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3740 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3689 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0313_1186 :
    rowColumnCheck integerGrams directData pair0313 1186 = true := by
  apply row_decoded_column integerGrams directData pair0313 pair1186
    1186 pair_query1186.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0313 pair1186
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0313 pair1186
      4 55 20 56 0
      0 0 0 0
      pair_query0313.permutations pair_query1186.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0313 pair1186
        313 1186 55 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0313 pair_query1186
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 56 55
        2 1 4 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query3807
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0198 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 56 20 55
        53 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0324 ordered_query1395
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 20 56 4
        53 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3705 ordered_query3756
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 56 20 4
        2 1 28 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3741 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1134 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0313_1316 :
    rowColumnCheck integerGrams directData pair0313 1316 = true := by
  apply row_decoded_column integerGrams directData pair0313 pair1316
    1316 pair_query1316.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0313 pair1316
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0313 pair1316
      4 55 23 51 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0313.permutations pair_query1316.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0313 pair1316
        313 1316 55 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0313 pair_query1316
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 51 55
        38 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0291 ordered_query3472
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 23 55
        17 1 4 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query1596
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 23 51 4
        17 1 18 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3708 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0734 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 51 23 4
        38 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3736 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0313_1478 :
    rowColumnCheck integerGrams directData pair0313 1478 = true := by
  apply row_decoded_column integerGrams directData pair0313 pair1478
    1478 pair_query1478.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0313 pair1478
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0313 pair1478
      4 55 27 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0313.permutations pair_query1478.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0313 pair1478
        313 1478 55 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0313 pair_query1478
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 47 55
        34 1 4 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query3204
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 27 55
        21 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0315 ordered_query1864
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 27 47 4
        21 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3712 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 47 27 4
        34 1 18 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3732 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0734 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0313_1523 :
    rowColumnCheck integerGrams directData pair0313 1523 = true := by
  apply row_decoded_column integerGrams directData pair0313 pair1523
    1523 pair_query1523.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0313 pair1523
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0313 pair1523
      4 55 28 53 0
      0 0 0 0
      pair_query0313.permutations pair_query1523.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0313 pair1523
        313 1523 55 3 0 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0313 pair_query1523
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 53 55
        98 2 9 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0296 ordered_query3606
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 28 55
        85 2 8 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0321 ordered_query1931
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 28 53 4
        85 2 15 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3713 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 53 28 4
        98 2 15 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3738 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0313_1560 :
    rowColumnCheck integerGrams directData pair0313 1560 = true := by
  apply row_decoded_column integerGrams directData pair0313 pair1560
    1560 pair_query1560.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0313 pair1560
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0313 pair1560
      4 55 29 52 0
      0 0 0 0
      pair_query0313.permutations pair_query1560.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0313 pair1560
        313 1560 55 3 0 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0313 pair_query1560
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 52 55
        102 2 8 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0297 ordered_query3539
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 52 29 55
        81 2 9 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0320 ordered_query1998
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 29 52 4
        81 2 15 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3714 ordered_query3488
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 52 29 4
        102 2 15 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3737 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0313_1737 :
    rowColumnCheck integerGrams directData pair0313 1737 = true := by
  apply row_decoded_column integerGrams directData pair0313 pair1737
    1737 pair_query1737.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0313 pair1737
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0313 pair1737
      4 55 34 54 0
      0 0 0 0
      pair_query0313.permutations pair_query1737.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0313 pair1737
        313 1737 55 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0313 pair_query1737
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 54 55
        32 1 4 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query3673
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0198 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 54 34 55
        23 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0322 ordered_query2333
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 34 54 4
        23 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3719 ordered_query3622
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 54 34 4
        32 1 28 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3739 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1134 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0313_1951 :
    rowColumnCheck integerGrams directData pair0313 1951 = true := by
  apply row_decoded_column integerGrams directData pair0313 pair1951
    1951 pair_query1951.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0313 pair1951
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0313 pair1951
      4 55 41 65 0
      0 0 0 0
      pair_query0313.permutations pair_query1951.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0313 pair1951
        313 1951 55 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0313 pair_query1951
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 65 55
        1 1 4 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query4410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0198 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 65 41 55
        54 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0333 ordered_query2802
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 41 65 4
        54 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3726 ordered_query4359
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 65 41 4
        1 1 28 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3750 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1134 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0313_2041 :
    rowColumnCheck integerGrams directData pair0313 2041 = true := by
  apply row_decoded_column integerGrams directData pair0313 pair2041
    2041 pair_query2041.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0313 pair2041
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0313 pair2041
      4 55 45 61 0
      0 0 0 0
      pair_query0313.permutations pair_query2041.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0313 pair2041
        313 2041 55 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0313 pair_query2041
        holo_map055 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 45 61 55
        39 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0313 ordered_query4142
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 45 55
        16 1 4 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query3070
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0198 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 45 61 4
        16 1 28 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3730 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 61 45 4
        39 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3746 ordered_query3019
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0314_0314 :
    rowColumnCheck integerGrams directData pair0314 314 = true := by
  apply row_decoded_column integerGrams directData pair0314 pair0314
    314 pair_query0314.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0314 pair0314
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0314 pair0314
      4 56 4 56 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0314.permutations pair_query0314.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0314 pair0314
        314 314 53 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0314 pair_query0314
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 56 56
        0 0 4 56 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0324 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 56 4 56
        53 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0324 ordered_query0324
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 4 56 4
        53 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3756 ordered_query3756
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 4 4
        0 0 56 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3808 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3756 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0314_1185 :
    rowColumnCheck integerGrams directData pair0314 1185 = true := by
  apply row_decoded_column integerGrams directData pair0314 pair1185
    1185 pair_query1185.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0314 pair1185
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0314 pair1185
      4 56 20 55 0
      0 0 0 0
      pair_query0314.permutations pair_query1185.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0314 pair1185
        314 1185 53 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0314 pair_query1185
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 55 56
        2 1 4 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query3741
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 55 20 56
        55 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0323 ordered_query1396
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 20 55 4
        55 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3772 ordered_query3689
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 55 20 4
        2 1 38 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3807 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1534 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0314_1485 :
    rowColumnCheck integerGrams directData pair0314 1485 = true := by
  apply row_decoded_column integerGrams directData pair0314 pair1485
    1485 pair_query1485.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0314 pair1485
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0314 pair1485
      4 56 27 54 0
      0 0 0 0
      pair_query0314.permutations pair_query1485.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0314 pair1485
        314 1485 53 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0314 pair_query1485
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 54 56
        34 1 4 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query3674
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 54 27 56
        23 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0322 ordered_query1865
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 27 54 4
        23 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3779 ordered_query3622
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 54 27 4
        34 1 38 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3806 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1534 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0314_1596 :
    rowColumnCheck integerGrams directData pair0314 1596 = true := by
  apply row_decoded_column integerGrams directData pair0314 pair1596
    1596 pair_query1596.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0314 pair1596
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0314 pair1596
      4 56 30 51 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0314.permutations pair_query1596.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0314 pair1596
        314 1596 53 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0314 pair_query1596
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 30 51 56
        36 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0298 ordered_query3473
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 30 56
        17 1 4 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query2066
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 30 51 4
        17 1 19 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3782 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0774 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 51 30 4
        36 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3803 ordered_query2014
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0314_1730 :
    rowColumnCheck integerGrams directData pair0314 1730 = true := by
  apply row_decoded_column integerGrams directData pair0314 pair1730
    1730 pair_query1730.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0314 pair1730
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0314 pair1730
      4 56 34 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0314.permutations pair_query1730.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0314 pair1730
        314 1730 53 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0314 pair_query1730
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 47 56
        32 1 4 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query3205
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 34 56
        21 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0315 ordered_query2334
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 34 47 4
        21 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3786 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 47 34 4
        32 1 18 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3799 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0734 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0314_1768 :
    rowColumnCheck integerGrams directData pair0314 1768 = true := by
  apply row_decoded_column integerGrams directData pair0314 pair1768
    1768 pair_query1768.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0314 pair1768
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0314 pair1768
      4 56 35 53 0
      0 0 0 0
      pair_query0314.permutations pair_query1768.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0314 pair1768
        314 1768 53 3 0 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0314 pair_query1768
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 35 53 56
        96 2 9 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0303 ordered_query3607
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 35 56
        85 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0321 ordered_query2401
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 35 53 4
        85 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3787 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 53 35 4
        96 2 15 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3805 ordered_query2349
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0314_1798 :
    rowColumnCheck integerGrams directData pair0314 1798 = true := by
  apply row_decoded_column integerGrams directData pair0314 pair1798
    1798 pair_query1798.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0314 pair1798
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0314 pair1798
      4 56 36 52 0
      0 0 0 0
      pair_query0314.permutations pair_query1798.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0314 pair1798
        314 1798 53 3 0 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0314 pair_query1798
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 36 52 56
        100 2 8 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0304 ordered_query3540
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 52 36 56
        81 2 9 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0320 ordered_query2468
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 36 52 4
        81 2 16 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3788 ordered_query3488
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 52 36 4
        100 2 15 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3804 ordered_query2416
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0314_1952 :
    rowColumnCheck integerGrams directData pair0314 1952 = true := by
  apply row_decoded_column integerGrams directData pair0314 pair1952
    1952 pair_query1952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0314 pair1952
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0314 pair1952
      4 56 41 66 0
      0 0 0 0
      pair_query0314.permutations pair_query1952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0314 pair1952
        314 1952 53 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0314 pair_query1952
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 66 56
        1 1 4 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query4478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 66 41 56
        52 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0334 ordered_query2803
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 41 66 4
        52 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3793 ordered_query4426
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 66 41 4
        1 1 29 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3818 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1174 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0314_2062 :
    rowColumnCheck integerGrams directData pair0314 2062 = true := by
  apply row_decoded_column integerGrams directData pair0314 pair2062
    2062 pair_query2062.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0314 pair2062
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0314 pair2062
      4 56 46 61 0
      0 0 0 0
      pair_query0314.permutations pair_query2062.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0314 pair2062
        314 2062 53 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0314 pair_query2062
        holo_map053 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 46 61 56
        37 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0314 ordered_query4143
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 46 56
        16 1 4 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query3138
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 46 61 4
        16 1 29 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3798 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 61 46 4
        37 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3813 ordered_query3086
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0315_0061 :
    rowColumnCheck integerGrams directData pair0315 61 = true := by
  apply row_decoded_column integerGrams directData pair0315 pair0061
    61 pair_query0061.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair0061
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0315 pair0061
      4 57 0 61 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query0315.permutations pair_query0061.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0315 pair0061
        315 61 20 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query0315 pair_query0061
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 61 57
        4 1 10 19 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query0268 ordered_query4144
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 0 57
        16 1 4 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query0329 ordered_query0057
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 0 61 4
        16 1 10 14 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query3819 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 61 0 4
        4 1 9 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query3880 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0360 (by decide +kernel))
  · exact scalar030_05

theorem coefficient_0315_0315 :
    rowColumnCheck integerGrams directData pair0315 315 = true := by
  apply row_decoded_column integerGrams directData pair0315 pair0315
    315 pair_query0315.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair0315
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0315 pair0315
      4 57 4 57 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query0315.permutations pair_query0315.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0315 pair0315
        315 315 20 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query0315 pair_query0315
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 57 57
        0 0 4 57 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0272 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0325 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 4 57
        20 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0325 ordered_query0325
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 4 57 4
        20 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query3823 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 4 4
        0 0 57 4 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query3876 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3823 (by decide +kernel))
  · exact scalar030_07

theorem coefficient_0315_0378 :
    rowColumnCheck integerGrams directData pair0315 378 = true := by
  apply row_decoded_column integerGrams directData pair0315 pair0378
    378 pair_query0378.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair0378
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0315 pair0378
      4 57 5 58 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0315.permutations pair_query0378.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0315 pair0378
        315 378 20 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0315 pair_query0378
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 58 57
        8 1 1 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query3943
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 58 5 57
        28 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0326 ordered_query0392
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 5 58 4
        28 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3824 ordered_query3890
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 58 5 4
        8 1 9 11 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3877 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0371 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0315_0440 :
    rowColumnCheck integerGrams directData pair0315 440 = true := by
  apply row_decoded_column integerGrams directData pair0315 pair0440
    440 pair_query0440.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair0440
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0315 pair0440
      4 57 6 59 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0315.permutations pair_query0440.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0315 pair0440
        315 440 20 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0315 pair_query0440
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 59 57
        136 1 1 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query4010
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 59 6 57
        156 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0327 ordered_query0459
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 6 59 4
        156 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3825 ordered_query3957
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 59 6 4
        136 1 9 11 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3878 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0371 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0315_0501 :
    rowColumnCheck integerGrams directData pair0315 501 = true := by
  apply row_decoded_column integerGrams directData pair0315 pair0501
    501 pair_query0501.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair0501
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0315 pair0501
      4 57 7 60 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0315.permutations pair_query0501.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0315 pair0501
        315 501 20 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0315 pair_query0501
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 60 57
        128 1 1 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query4077
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 60 7 57
        148 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0328 ordered_query0526
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 7 60 4
        148 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3826 ordered_query4024
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 60 7 4
        128 1 9 11 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3879 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0371 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0315_0563 :
    rowColumnCheck integerGrams directData pair0315 563 = true := by
  apply row_decoded_column integerGrams directData pair0315 pair0563
    563 pair_query0563.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair0563
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0315 pair0563
      4 57 8 63 0
      0 0 0 0
      pair_query0315.permutations pair_query0563.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0315 pair0563
        315 563 20 2 1 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0315 pair_query0563
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 63 57
        64 1 30 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0276 ordered_query4278
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 63 8 57
        84 2 8 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0331 ordered_query0593
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 8 63 4
        84 2 10 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3827 ordered_query4225
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 63 8 4
        64 1 9 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3882 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0380 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0315_0788 :
    rowColumnCheck integerGrams directData pair0315 788 = true := by
  apply row_decoded_column integerGrams directData pair0315 pair0788
    788 pair_query0788.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair0788
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0315 pair0788
      4 57 12 62 0
      0 0 0 0
      pair_query0315.permutations pair_query0788.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0315 pair0788
        315 788 20 2 1 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0315 pair_query0788
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 62 57
        68 1 20 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0280 ordered_query4211
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0819 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 62 12 57
        80 2 9 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0330 ordered_query0861
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 12 62 4
        80 2 10 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3831 ordered_query4158
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 62 12 4
        68 1 9 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3881 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0390 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0315_1194 :
    rowColumnCheck integerGrams directData pair0315 1194 = true := by
  apply row_decoded_column integerGrams directData pair0315 pair1194
    1194 pair_query1194.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair1194
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0315 pair1194
      4 57 20 64 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0315.permutations pair_query1194.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0315 pair1194
        315 1194 20 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0315 pair_query1194
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 64 57
        2 1 4 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query4345
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 64 20 57
        22 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0332 ordered_query1397
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 20 64 4
        22 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3839 ordered_query4292
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 64 20 4
        2 1 9 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3883 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0374 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0315_1496 :
    rowColumnCheck integerGrams directData pair0315 1496 = true := by
  apply row_decoded_column integerGrams directData pair0315 pair1496
    1496 pair_query1496.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair1496
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0315 pair1496
      4 57 27 65 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0315.permutations pair_query1496.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0315 pair1496
        315 1496 20 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0315 pair_query1496
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 65 57
        34 1 4 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query4412
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 65 27 57
        54 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0333 ordered_query1866
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 27 65 4
        54 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3846 ordered_query4359
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 65 27 4
        34 1 9 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3884 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0374 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0315_1749 :
    rowColumnCheck integerGrams directData pair0315 1749 = true := by
  apply row_decoded_column integerGrams directData pair0315 pair1749
    1749 pair_query1749.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair1749
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0315 pair1749
      4 57 34 66 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0315.permutations pair_query1749.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0315 pair1749
        315 1749 20 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0315 pair_query1749
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 66 57
        32 1 4 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query4479
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 66 34 57
        52 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0334 ordered_query2335
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 34 66 4
        52 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3853 ordered_query4426
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 66 34 4
        32 1 9 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3885 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0374 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0315_1827 :
    rowColumnCheck integerGrams directData pair0315 1827 = true := by
  apply row_decoded_column integerGrams directData pair0315 pair1827
    1827 pair_query1827.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair1827
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0315 pair1827
      4 57 37 51 0
      0 0 0 0
      pair_query0315.permutations pair_query1827.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0315 pair1827
        315 1827 20 2 1 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0315 pair_query1827
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 51 57
        5 2 1 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0305 ordered_query3474
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 37 57
        17 1 4 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query2536
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 37 51 4
        17 1 30 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3856 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 51 37 4
        5 2 24 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3870 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0315_1933 :
    rowColumnCheck integerGrams directData pair0315 1933 = true := by
  apply row_decoded_column integerGrams directData pair0315 pair1933
    1933 pair_query1933.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair1933
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0315 pair1933
      4 57 41 47 0
      0 0 0 0
      pair_query0315.permutations pair_query1933.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0315 pair1933
        315 1933 20 2 1 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0315 pair_query1933
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 47 57
        1 1 4 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query3206
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 41 57
        21 2 1 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0315 ordered_query2804
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 41 47 4
        21 2 24 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3860 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 47 41 4
        1 1 30 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3866 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0315_1964 :
    rowColumnCheck integerGrams directData pair0315 1964 = true := by
  apply row_decoded_column integerGrams directData pair0315 pair1964
    1964 pair_query1964.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair1964
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0315 pair1964
      4 57 42 53 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0315.permutations pair_query1964.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0315 pair1964
        315 1964 20 2 1 13 14
        1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0315 pair_query1964
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 42 53 57
        65 2 9 21 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0310 ordered_query3608
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 42 57
        85 2 8 21 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0321 ordered_query2871
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 42 53 4
        85 2 24 19 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3861 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 53 42 4
        65 2 24 18 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3872 ordered_query2818
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0690 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0315_1987 :
    rowColumnCheck integerGrams directData pair0315 1987 = true := by
  apply row_decoded_column integerGrams directData pair0315 pair1987
    1987 pair_query1987.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0315 pair1987
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0315 pair1987
      4 57 43 52 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0315.permutations pair_query1987.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0315 pair1987
        315 1987 20 2 1 12 14
        1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0315 pair_query1987
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 52 57
        69 2 8 21 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0311 ordered_query3541
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 52 43 57
        81 2 9 21 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0320 ordered_query2938
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 43 52 4
        81 2 24 18 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3862 ordered_query3488
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0690 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 52 43 4
        69 2 24 19 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3871 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0316_0127 :
    rowColumnCheck integerGrams directData pair0316 127 = true := by
  apply row_decoded_column integerGrams directData pair0316 pair0127
    127 pair_query0127.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0316 pair0127
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0316 pair0127
      4 58 1 61 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0316.permutations pair_query0127.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0316 pair0127
        316 127 28 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0316 pair_query0127
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 1 61 58
        12 2 10 16 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0269 ordered_query4145
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 1 58
        16 1 4 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query0125
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 1 61 4
        16 1 11 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3887 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0454 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 61 1 4
        12 2 7 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3947 ordered_query0071
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0197 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0316_0316 :
    rowColumnCheck integerGrams directData pair0316 316 = true := by
  apply row_decoded_column integerGrams directData pair0316 pair0316
    316 pair_query0316.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0316 pair0316
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0316 pair0316
      4 58 4 58 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0316.permutations pair_query0316.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0316 pair0316
        316 316 28 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0316 pair_query0316
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 58 58
        0 0 4 58 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query3944
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 58 4 58
        28 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0326 ordered_query0326
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 4 58 4
        28 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3890 ordered_query3890
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 58 4 4
        0 0 58 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3944 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3890 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0316_0377 :
    rowColumnCheck integerGrams directData pair0316 377 = true := by
  apply row_decoded_column integerGrams directData pair0316 pair0377
    377 pair_query0377.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0316 pair0377
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0316 pair0377
      4 58 5 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0316.permutations pair_query0377.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0316 pair0377
        316 377 28 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0316 pair_query0377
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 57 58
        8 1 1 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query3877
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 5 58
        20 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0325 ordered_query0393
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 5 57 4
        20 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3891 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 57 5 4
        8 1 19 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3943 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0771 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0316_0441 :
    rowColumnCheck integerGrams directData pair0316 441 = true := by
  apply row_decoded_column integerGrams directData pair0316 pair0441
    441 pair_query0441.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0316 pair0441
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0316 pair0441
      4 58 6 60 0
      0 0 0 0
      pair_query0316.permutations pair_query0441.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0316 pair0441
        316 441 28 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0316 pair_query0441
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 60 58
        136 1 1 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query4078
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 60 6 58
        148 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0328 ordered_query0460
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 6 60 4
        148 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3892 ordered_query4024
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 60 6 4
        136 1 29 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3946 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1171 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0316_0500 :
    rowColumnCheck integerGrams directData pair0316 500 = true := by
  apply row_decoded_column integerGrams directData pair0316 pair0500
    500 pair_query0500.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0316 pair0500
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0316 pair0500
      4 58 7 59 0
      0 0 0 0
      pair_query0316.permutations pair_query0500.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0316 pair0500
        316 500 28 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0316 pair_query0500
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 59 58
        128 1 1 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query4011
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 59 7 58
        156 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0327 ordered_query0527
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 7 59 4
        156 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3893 ordered_query3957
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 59 7 4
        128 1 39 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3945 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1571 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0316_0621 :
    rowColumnCheck integerGrams directData pair0316 621 = true := by
  apply row_decoded_column integerGrams directData pair0316 pair0621
    621 pair_query0621.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0316 pair0621
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0316 pair0621
      4 58 9 63 0
      0 0 0 0
      pair_query0316.permutations pair_query0621.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0316 pair0621
        316 621 28 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0316 pair_query0621
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 9 63 58
        72 2 24 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0277 ordered_query4279
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0688 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 63 9 58
        84 2 8 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0331 ordered_query0661
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 9 63 4
        84 2 11 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3895 ordered_query4225
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 63 9 4
        72 2 7 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3949 ordered_query0607
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0316_0842 :
    rowColumnCheck integerGrams directData pair0316 842 = true := by
  apply row_decoded_column integerGrams directData pair0316 pair0842
    842 pair_query0842.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0316 pair0842
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0316 pair0842
      4 58 13 62 0
      0 0 0 0
      pair_query0316.permutations pair_query0842.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0316 pair0842
        316 842 28 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0316 pair_query0842
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 13 62 58
        76 2 20 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0281 ordered_query4212
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 62 13 58
        80 2 9 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0330 ordered_query0929
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 13 62 4
        80 2 11 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3899 ordered_query4158
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 62 13 4
        76 2 7 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3948 ordered_query0875
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0316_1856 :
    rowColumnCheck integerGrams directData pair0316 1856 = true := by
  apply row_decoded_column integerGrams directData pair0316 pair1856
    1856 pair_query1856.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0316 pair1856
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0316 pair1856
      4 58 38 51 0
      0 0 0 0
      pair_query0316.permutations pair_query1856.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0316 pair1856
        316 1856 28 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0316 pair_query1856
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 38 51 58
        13 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0306 ordered_query3475
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 38 58
        17 1 4 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query2604
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 38 51 4
        17 1 31 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3924 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 51 38 4
        13 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3937 ordered_query2550
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0316_1934 :
    rowColumnCheck integerGrams directData pair0316 1934 = true := by
  apply row_decoded_column integerGrams directData pair0316 pair1934
    1934 pair_query1934.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0316 pair1934
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0316 pair1934
      4 58 41 48 0
      0 0 0 0
      pair_query0316.permutations pair_query1934.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0316 pair1934
        316 1934 28 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0316 pair_query1934
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 48 58
        1 1 4 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query3274
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 48 41 58
        29 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0316 ordered_query2805
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 41 48 4
        29 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3927 ordered_query3220
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 48 41 4
        1 1 31 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3934 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1254 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0317_0192 :
    rowColumnCheck integerGrams directData pair0317 192 = true := by
  apply row_decoded_column integerGrams directData pair0317 pair0192
    192 pair_query0192.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0317 pair0192
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0317 pair0192
      4 59 2 61 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0317.permutations pair_query0192.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0317 pair0192
        317 192 156 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0317 pair_query0192
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 2 61 59
        140 2 10 16 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0270 ordered_query4146
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 2 59
        16 1 4 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query0193
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 2 61 4
        16 1 12 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3955 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 61 2 4
        140 2 7 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4014 ordered_query0138
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0197 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0317_0317 :
    rowColumnCheck integerGrams directData pair0317 317 = true := by
  apply row_decoded_column integerGrams directData pair0317 pair0317
    317 pair_query0317.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0317 pair0317
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0317 pair0317
      4 59 4 59 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0317.permutations pair_query0317.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0317 pair0317
        317 317 156 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0317 pair_query0317
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 59 59
        0 0 4 59 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 59 4 59
        156 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0327 ordered_query0327
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 4 59 4
        156 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3957 ordered_query3957
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 4 4
        0 0 59 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4012 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3957 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0317_0380 :
    rowColumnCheck integerGrams directData pair0317 380 = true := by
  apply row_decoded_column integerGrams directData pair0317 pair0380
    380 pair_query0380.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0317 pair0380
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0317 pair0380
      4 59 5 60 0
      0 0 0 0
      pair_query0317.permutations pair_query0380.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0317 pair0380
        317 380 156 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0317 pair_query0380
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 60 59
        8 1 1 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query4079
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 60 5 59
        148 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0328 ordered_query0394
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 5 60 4
        148 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3958 ordered_query4024
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 60 5 4
        8 1 29 11 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4013 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1171 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0317_0438 :
    rowColumnCheck integerGrams directData pair0317 438 = true := by
  apply row_decoded_column integerGrams directData pair0317 pair0438
    438 pair_query0438.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0317 pair0438
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0317 pair0438
      4 59 6 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0317.permutations pair_query0438.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0317 pair0438
        317 438 156 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0317 pair_query0438
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 57 59
        136 1 1 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query3878
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 6 59
        20 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0325 ordered_query0461
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 6 57 4
        20 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3959 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 57 6 4
        136 1 19 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4010 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0771 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0317_0499 :
    rowColumnCheck integerGrams directData pair0317 499 = true := by
  apply row_decoded_column integerGrams directData pair0317 pair0499
    499 pair_query0499.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0317 pair0499
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0317 pair0499
      4 59 7 58 0
      0 0 0 0
      pair_query0317.permutations pair_query0499.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0317 pair0499
        317 499 156 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0317 pair_query0499
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 58 59
        128 1 1 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query3945
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 58 7 59
        28 3 1 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0326 ordered_query0528
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 7 58 4
        28 3 9 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3960 ordered_query3890
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 58 7 4
        128 1 29 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4011 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1171 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0317_0678 :
    rowColumnCheck integerGrams directData pair0317 678 = true := by
  apply row_decoded_column integerGrams directData pair0317 pair0678
    678 pair_query0678.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0317 pair0678
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0317 pair0678
      4 59 10 63 0
      0 0 0 0
      pair_query0317.permutations pair_query0678.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0317 pair0678
        317 678 156 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0317 pair_query0678
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 10 63 59
        200 2 24 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0278 ordered_query4280
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0688 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 63 10 59
        84 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0331 ordered_query0729
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 10 63 4
        84 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3963 ordered_query4225
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 63 10 4
        200 2 7 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4016 ordered_query0674
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0317_0895 :
    rowColumnCheck integerGrams directData pair0317 895 = true := by
  apply row_decoded_column integerGrams directData pair0317 pair0895
    895 pair_query0895.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0317 pair0895
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0317 pair0895
      4 59 14 62 0
      0 0 0 0
      pair_query0317.permutations pair_query0895.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0317 pair0895
        317 895 156 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0317 pair_query0895
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 14 62 59
        204 2 20 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0282 ordered_query4213
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 62 14 59
        80 2 9 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0330 ordered_query0997
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 14 62 4
        80 2 12 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3967 ordered_query4158
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 62 14 4
        204 2 7 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4015 ordered_query0942
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0317_1884 :
    rowColumnCheck integerGrams directData pair0317 1884 = true := by
  apply row_decoded_column integerGrams directData pair0317 pair1884
    1884 pair_query1884.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0317 pair1884
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0317 pair1884
      4 59 39 51 0
      0 0 0 0
      pair_query0317.permutations pair_query1884.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0317 pair1884
        317 1884 156 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0317 pair_query1884
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 39 51 59
        141 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0307 ordered_query3476
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 39 59
        17 1 4 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query2672
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 39 51 4
        17 1 32 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3992 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 51 39 4
        141 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4004 ordered_query2617
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0317_1935 :
    rowColumnCheck integerGrams directData pair0317 1935 = true := by
  apply row_decoded_column integerGrams directData pair0317 pair1935
    1935 pair_query1935.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0317 pair1935
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0317 pair1935
      4 59 41 49 0
      0 0 0 0
      pair_query0317.permutations pair_query1935.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0317 pair1935
        317 1935 156 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0317 pair_query1935
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 49 59
        1 1 4 22 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query3342
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 49 41 59
        157 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0317 ordered_query2806
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 41 49 4
        157 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3994 ordered_query3287
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 49 41 4
        1 1 32 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4002 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1294 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0318_0256 :
    rowColumnCheck integerGrams directData pair0318 256 = true := by
  apply row_decoded_column integerGrams directData pair0318 pair0256
    256 pair_query0256.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0318 pair0256
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0318 pair0256
      4 60 3 61 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0318.permutations pair_query0256.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0318 pair0256
        318 256 148 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0318 pair_query0256
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 3 61 60
        132 2 10 16 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0271 ordered_query4147
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 3 60
        16 1 4 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query0261
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 3 61 4
        16 1 13 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4023 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 61 3 4
        132 2 7 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4081 ordered_query0205
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0197 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0318_0318 :
    rowColumnCheck integerGrams directData pair0318 318 = true := by
  apply row_decoded_column integerGrams directData pair0318 pair0318
    318 pair_query0318.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0318 pair0318
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0318 pair0318
      4 60 4 60 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0318.permutations pair_query0318.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0318 pair0318
        318 318 148 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0318 pair_query0318
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 60 60
        0 0 4 60 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 60 4 60
        148 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0328 ordered_query0328
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 4 60 4
        148 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4024 ordered_query4024
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 4 4
        0 0 60 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4080 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4024 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0318_0379 :
    rowColumnCheck integerGrams directData pair0318 379 = true := by
  apply row_decoded_column integerGrams directData pair0318 pair0379
    379 pair_query0379.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0318 pair0379
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0318 pair0379
      4 60 5 59 0
      0 0 0 0
      pair_query0318.permutations pair_query0379.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0318 pair0379
        318 379 148 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0318 pair_query0379
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 59 60
        8 1 1 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query4013
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 59 5 60
        156 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0327 ordered_query0395
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 5 59 4
        156 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4025 ordered_query3957
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 59 5 4
        8 1 39 11 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4079 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1571 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0318_0439 :
    rowColumnCheck integerGrams directData pair0318 439 = true := by
  apply row_decoded_column integerGrams directData pair0318 pair0439
    439 pair_query0439.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0318 pair0439
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0318 pair0439
      4 60 6 58 0
      0 0 0 0
      pair_query0318.permutations pair_query0439.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0318 pair0439
        318 439 148 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0318 pair_query0439
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 58 60
        136 1 1 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query3946
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 58 6 60
        28 3 1 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0326 ordered_query0462
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 6 58 4
        28 3 10 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4026 ordered_query3890
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 58 6 4
        136 1 39 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4078 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1571 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0318_0498 :
    rowColumnCheck integerGrams directData pair0318 498 = true := by
  apply row_decoded_column integerGrams directData pair0318 pair0498
    498 pair_query0498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0318 pair0498
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0318 pair0498
      4 60 7 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0318.permutations pair_query0498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0318 pair0498
        318 498 148 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0318 pair_query0498
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 57 60
        128 1 1 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query3879
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 7 60
        20 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0325 ordered_query0529
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 7 57 4
        20 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4027 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 57 7 4
        128 1 19 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4077 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0771 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0318_0734 :
    rowColumnCheck integerGrams directData pair0318 734 = true := by
  apply row_decoded_column integerGrams directData pair0318 pair0734
    734 pair_query0734.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0318 pair0734
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0318 pair0734
      4 60 11 63 0
      0 0 0 0
      pair_query0318.permutations pair_query0734.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0318 pair0734
        318 734 148 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0318 pair_query0734
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 11 63 60
        192 2 24 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0279 ordered_query4281
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0688 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 63 11 60
        84 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0331 ordered_query0797
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 11 63 4
        84 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4031 ordered_query4225
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 63 11 4
        192 2 7 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4083 ordered_query0741
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0217 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0318_0947 :
    rowColumnCheck integerGrams directData pair0318 947 = true := by
  apply row_decoded_column integerGrams directData pair0318 pair0947
    947 pair_query0947.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0318 pair0947
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0318 pair0947
      4 60 15 62 0
      0 0 0 0
      pair_query0318.permutations pair_query0947.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0318 pair0947
        318 947 148 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0318 pair_query0947
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 15 62 60
        196 2 20 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0283 ordered_query4214
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 62 15 60
        80 2 9 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0330 ordered_query1065
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 15 62 4
        80 2 13 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4035 ordered_query4158
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 62 15 4
        196 2 7 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4082 ordered_query1009
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0318_1911 :
    rowColumnCheck integerGrams directData pair0318 1911 = true := by
  apply row_decoded_column integerGrams directData pair0318 pair1911
    1911 pair_query1911.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0318 pair1911
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0318 pair1911
      4 60 40 51 0
      0 0 0 0
      pair_query0318.permutations pair_query1911.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0318 pair1911
        318 1911 148 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0318 pair_query1911
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 40 51 60
        133 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0308 ordered_query3477
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 40 60
        17 1 4 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query2740
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 40 51 4
        17 1 33 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4060 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1334 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 51 40 4
        133 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4071 ordered_query2684
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0318_1936 :
    rowColumnCheck integerGrams directData pair0318 1936 = true := by
  apply row_decoded_column integerGrams directData pair0318 pair1936
    1936 pair_query1936.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0318 pair1936
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0318 pair1936
      4 60 41 50 0
      0 0 0 0
      pair_query0318.permutations pair_query1936.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0318 pair1936
        318 1936 148 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0318 pair_query1936
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 50 60
        1 1 4 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query3410
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 50 41 60
        149 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0318 ordered_query2807
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 41 50 4
        149 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4061 ordered_query3354
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 50 41 4
        1 1 33 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4070 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1334 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0319_0057 :
    rowColumnCheck integerGrams directData pair0319 57 = true := by
  apply row_decoded_column integerGrams directData pair0319 pair0057
    57 pair_query0057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair0057
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0319 pair0057
      4 61 0 57 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0319.permutations pair_query0057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0319 pair0057
        319 57 16 1 4 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0319 pair_query0057
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 57 61
        4 1 10 9 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0268 ordered_query3880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0409 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 0 61
        20 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0325 ordered_query0061
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 0 57 4
        20 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query4087 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 57 0 4
        4 1 19 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query4144 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0760 (by decide +kernel))
  · exact scalar057_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0319_0124 :
    rowColumnCheck integerGrams directData pair0319 124 = true := by
  apply row_decoded_column integerGrams directData pair0319 pair0124
    124 pair_query0124.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair0124
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0319 pair0124
      4 61 1 58 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0319.permutations pair_query0124.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0319 pair0124
        319 124 16 1 4 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0319 pair_query0124
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 1 58 61
        12 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0269 ordered_query3947
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 58 1 61
        28 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0326 ordered_query0128
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 1 58 4
        28 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4088 ordered_query3890
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 58 1 4
        12 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4145 ordered_query0071
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0319_0190 :
    rowColumnCheck integerGrams directData pair0319 190 = true := by
  apply row_decoded_column integerGrams directData pair0319 pair0190
    190 pair_query0190.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair0190
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0319 pair0190
      4 61 2 59 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0319.permutations pair_query0190.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0319 pair0190
        319 190 16 1 4 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0319 pair_query0190
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 2 59 61
        140 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0270 ordered_query4014
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 59 2 61
        156 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0327 ordered_query0195
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 2 59 4
        156 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4089 ordered_query3957
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 59 2 4
        140 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4146 ordered_query0138
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0319_0255 :
    rowColumnCheck integerGrams directData pair0319 255 = true := by
  apply row_decoded_column integerGrams directData pair0319 pair0255
    255 pair_query0255.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair0255
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0319 pair0255
      4 61 3 60 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0319.permutations pair_query0255.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0319 pair0255
        319 255 16 1 4 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0319 pair_query0255
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 3 60 61
        132 2 10 7 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0271 ordered_query4081
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 60 3 61
        148 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0328 ordered_query0262
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 3 60 4
        148 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4090 ordered_query4024
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 60 3 4
        132 2 16 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4147 ordered_query0205
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0449 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0319_0319 :
    rowColumnCheck integerGrams directData pair0319 319 = true := by
  apply row_decoded_column integerGrams directData pair0319 pair0319
    319 pair_query0319.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair0319
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0319 pair0319
      4 61 4 61 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0319.permutations pair_query0319.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0319 pair0319
        319 319 16 1 4 4 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0319 pair_query0319
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 61 61
        0 0 4 61 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0329 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 4 61
        16 1 4 4 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query0329
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 4 61 4
        16 1 14 14 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query4091 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 4 4
        0 0 61 4 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query4148 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4091 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0319_0562 :
    rowColumnCheck integerGrams directData pair0319 562 = true := by
  apply row_decoded_column integerGrams directData pair0319 pair0562
    562 pair_query0562.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair0562
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0319 pair0562
      4 61 8 62 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0319.permutations pair_query0562.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0319 pair0562
        319 562 16 1 4 5 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0319 pair_query0562
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 62 61
        64 1 30 29 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0276 ordered_query4215
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 62 8 61
        80 2 9 8 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0330 ordered_query0597
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 8 62 4
        80 2 19 18 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query4095 ordered_query4158
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 62 8 4
        64 1 39 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query4149 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1580 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0319_0789 :
    rowColumnCheck integerGrams directData pair0319 789 = true := by
  apply row_decoded_column integerGrams directData pair0319 pair0789
    789 pair_query0789.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair0789
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0319 pair0789
      4 61 12 63 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0319.permutations pair_query0789.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0319 pair0789
        319 789 16 1 4 6 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0319 pair_query0789
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 63 61
        68 1 20 39 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0280 ordered_query4282
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0839 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 63 12 61
        84 2 8 9 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0331 ordered_query0865
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 12 63 4
        84 2 18 19 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query4099 ordered_query4225
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 63 12 4
        68 1 29 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query4150 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1190 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0319_1000 :
    rowColumnCheck integerGrams directData pair0319 1000 = true := by
  apply row_decoded_column integerGrams directData pair0319 pair1000
    1000 pair_query1000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair1000
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0319 pair1000
      4 61 16 64 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0319.permutations pair_query1000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0319 pair1000
        319 1000 16 1 4 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0319 pair_query1000
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 16 64 61
        6 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0284 ordered_query4349
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 64 16 61
        22 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0332 ordered_query1133
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 16 64 4
        22 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4103 ordered_query4292
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 64 16 4
        6 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4151 ordered_query1076
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0319_1330 :
    rowColumnCheck integerGrams directData pair0319 1330 = true := by
  apply row_decoded_column integerGrams directData pair0319 pair1330
    1330 pair_query1330.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair1330
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0319 pair1330
      4 61 23 65 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0319.permutations pair_query1330.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0319 pair1330
        319 1330 16 1 4 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0319 pair_query1330
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 65 61
        38 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0291 ordered_query4416
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 65 23 61
        54 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0333 ordered_query1602
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 23 65 4
        54 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4110 ordered_query4359
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 65 23 4
        38 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4152 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0319_1611 :
    rowColumnCheck integerGrams directData pair0319 1611 = true := by
  apply row_decoded_column integerGrams directData pair0319 pair1611
    1611 pair_query1611.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair1611
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0319 pair1611
      4 61 30 66 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0319.permutations pair_query1611.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0319 pair1611
        319 1611 16 1 4 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0319 pair_query1611
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 30 66 61
        36 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0298 ordered_query4483
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 66 30 61
        52 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0334 ordered_query2071
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 30 66 4
        52 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query4117 ordered_query4426
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 66 30 4
        36 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query4153 ordered_query2014
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0319_1823 :
    rowColumnCheck integerGrams directData pair0319 1823 = true := by
  apply row_decoded_column integerGrams directData pair0319 pair1823
    1823 pair_query1823.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair1823
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0319 pair1823
      4 61 37 47 0
      0 0 0 0
      pair_query0319.permutations pair_query1823.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0319 pair1823
        319 1823 16 1 4 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0319 pair_query1823
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 47 61
        5 2 1 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0305 ordered_query3210
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 37 61
        21 2 1 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0315 ordered_query2540
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 37 47 4
        21 2 25 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4124 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 47 37 4
        5 2 25 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4134 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0319_1853 :
    rowColumnCheck integerGrams directData pair0319 1853 = true := by
  apply row_decoded_column integerGrams directData pair0319 pair1853
    1853 pair_query1853.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair1853
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0319 pair1853
      4 61 38 48 0
      0 0 0 0
      pair_query0319.permutations pair_query1853.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0319 pair1853
        319 1853 16 1 4 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0319 pair_query1853
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 38 48 61
        13 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0306 ordered_query3277
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 48 38 61
        29 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0316 ordered_query2607
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 38 48 4
        29 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4125 ordered_query3220
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 48 38 4
        13 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4135 ordered_query2550
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0319_1882 :
    rowColumnCheck integerGrams directData pair0319 1882 = true := by
  apply row_decoded_column integerGrams directData pair0319 pair1882
    1882 pair_query1882.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair1882
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0319 pair1882
      4 61 39 49 0
      0 0 0 0
      pair_query0319.permutations pair_query1882.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0319 pair1882
        319 1882 16 1 4 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0319 pair_query1882
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 39 49 61
        141 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0307 ordered_query3344
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 49 39 61
        157 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0317 ordered_query2674
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 39 49 4
        157 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4126 ordered_query3287
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 49 39 4
        141 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4136 ordered_query2617
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0319_1910 :
    rowColumnCheck integerGrams directData pair0319 1910 = true := by
  apply row_decoded_column integerGrams directData pair0319 pair1910
    1910 pair_query1910.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair1910
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0319 pair1910
      4 61 40 50 0
      0 0 0 0
      pair_query0319.permutations pair_query1910.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0319 pair1910
        319 1910 16 1 4 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0319 pair_query1910
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 40 50 61
        133 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0308 ordered_query3411
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 50 40 61
        149 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0318 ordered_query2741
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 40 50 4
        149 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4127 ordered_query3354
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 50 40 4
        133 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4137 ordered_query2684
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0319_1937 :
    rowColumnCheck integerGrams directData pair0319 1937 = true := by
  apply row_decoded_column integerGrams directData pair0319 pair1937
    1937 pair_query1937.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair1937
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0319 pair1937
      4 61 41 51 0
      0 0 0 0
      pair_query0319.permutations pair_query1937.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0319 pair1937
        319 1937 16 1 4 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0319 pair_query1937
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 51 61
        1 1 4 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query3478
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 41 61
        17 1 4 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query2808
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 41 51 4
        17 1 34 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4128 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 51 41 4
        1 1 34 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4138 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1374 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0319_1963 :
    rowColumnCheck integerGrams directData pair0319 1963 = true := by
  apply row_decoded_column integerGrams directData pair0319 pair1963
    1963 pair_query1963.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair1963
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0319 pair1963
      4 61 42 52 0
      0 0 0 0
      pair_query0319.permutations pair_query1963.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0319 pair1963
        319 1963 16 1 4 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0319 pair_query1963
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 42 52 61
        65 2 9 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0310 ordered_query3545
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 52 42 61
        81 2 9 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0320 ordered_query2875
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 42 52 4
        81 2 27 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4129 ordered_query3488
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0774 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 52 42 4
        65 2 27 18 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4139 ordered_query2818
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0774 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0319_1988 :
    rowColumnCheck integerGrams directData pair0319 1988 = true := by
  apply row_decoded_column integerGrams directData pair0319 pair1988
    1988 pair_query1988.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair1988
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0319 pair1988
      4 61 43 53 0
      0 0 0 0
      pair_query0319.permutations pair_query1988.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0319 pair1988
        319 1988 16 1 4 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0319 pair_query1988
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 53 61
        69 2 8 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0311 ordered_query3612
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 43 61
        85 2 8 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0321 ordered_query2942
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 43 53 4
        85 2 26 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4130 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 53 43 4
        69 2 26 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4140 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0319_2012 :
    rowColumnCheck integerGrams directData pair0319 2012 = true := by
  apply row_decoded_column integerGrams directData pair0319 pair2012
    2012 pair_query2012.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair2012
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0319 pair2012
      4 61 44 54 0
      0 0 0 0
      pair_query0319.permutations pair_query2012.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0319 pair2012
        319 2012 16 1 4 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0319 pair_query2012
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 44 54 61
        7 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0312 ordered_query3679
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 54 44 61
        23 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0322 ordered_query3009
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 44 54 4
        23 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4131 ordered_query3622
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 54 44 4
        7 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4141 ordered_query2952
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0319_2035 :
    rowColumnCheck integerGrams directData pair0319 2035 = true := by
  apply row_decoded_column integerGrams directData pair0319 pair2035
    2035 pair_query2035.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair2035
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0319 pair2035
      4 61 45 55 0
      0 0 0 0
      pair_query0319.permutations pair_query2035.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0319 pair2035
        319 2035 16 1 4 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0319 pair_query2035
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 45 55 61
        39 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0313 ordered_query3746
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 55 45 61
        55 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0323 ordered_query3076
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 45 55 4
        55 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4132 ordered_query3689
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 55 45 4
        39 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4142 ordered_query3019
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0319_2057 :
    rowColumnCheck integerGrams directData pair0319 2057 = true := by
  apply row_decoded_column integerGrams directData pair0319 pair2057
    2057 pair_query2057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0319 pair2057
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0319 pair2057
      4 61 46 56 0
      0 0 0 0
      pair_query0319.permutations pair_query2057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0319 pair2057
        319 2057 16 1 4 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0319 pair_query2057
        holo_map016 holo_dim1 holo_nums1
        entry_holo1_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 46 56 61
        37 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0314 ordered_query3813
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 56 46 61
        53 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0324 ordered_query3143
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 46 56 4
        53 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4133 ordered_query3756
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 56 46 4
        37 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4143 ordered_query3086
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0320_0063 :
    rowColumnCheck integerGrams directData pair0320 63 = true := by
  apply row_decoded_column integerGrams directData pair0320 pair0063
    63 pair_query0063.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair0063
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0320 pair0063
      4 62 0 63 0
      0 0 0 0
      pair_query0320.permutations pair_query0063.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0320 pair0063
        320 63 80 2 9 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0320 pair_query0063
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 63 62
        4 1 10 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0268 ordered_query4283
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 63 0 62
        84 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0331 ordered_query0062
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 0 63 4
        84 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4154 ordered_query4225
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 63 0 4
        4 1 29 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4217 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1160 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0320_0320 :
    rowColumnCheck integerGrams directData pair0320 320 = true := by
  apply row_decoded_column integerGrams directData pair0320 pair0320
    320 pair_query0320.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair0320
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0320 pair0320
      4 62 4 62 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0320.permutations pair_query0320.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0320 pair0320
        320 320 80 2 9 9 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0320 pair_query0320
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 62 62
        0 0 4 62 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0330 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 62 4 62
        80 2 9 9 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0330 ordered_query0330
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 4 62 4
        80 2 18 18 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query4158 ordered_query4158
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 4 4
        0 0 62 4 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4216 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4158 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0320_0561 :
    rowColumnCheck integerGrams directData pair0320 561 = true := by
  apply row_decoded_column integerGrams directData pair0320 pair0561
    561 pair_query0561.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair0561
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0320 pair0561
      4 62 8 61 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0320.permutations pair_query0561.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0320 pair0561
        320 561 80 2 9 8 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0320 pair_query0561
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 61 62
        64 1 30 39 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0276 ordered_query4149
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 8 62
        16 1 4 5 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query0598
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 8 61 4
        16 1 15 14 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query4162 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 61 8 4
        64 1 29 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query4215 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1180 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0320_0783 :
    rowColumnCheck integerGrams directData pair0320 783 = true := by
  apply row_decoded_column integerGrams directData pair0320 pair0783
    783 pair_query0783.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair0783
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0320 pair0783
      4 62 12 57 0
      0 0 0 0
      pair_query0320.permutations pair_query0783.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0320 pair0783
        320 783 80 2 9 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0320 pair_query0783
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 57 62
        68 1 20 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0280 ordered_query3881
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0809 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 12 62
        20 2 1 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0325 ordered_query0866
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 12 57 4
        20 2 18 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4166 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 57 12 4
        68 1 19 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4211 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0790 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0320_0838 :
    rowColumnCheck integerGrams directData pair0320 838 = true := by
  apply row_decoded_column integerGrams directData pair0320 pair0838
    838 pair_query0838.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair0838
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0320 pair0838
      4 62 13 58 0
      0 0 0 0
      pair_query0320.permutations pair_query0838.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0320 pair0838
        320 838 80 2 9 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0320 pair_query0838
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 13 58 62
        76 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0281 ordered_query3948
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 58 13 62
        28 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0326 ordered_query0933
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 13 58 4
        28 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4167 ordered_query3890
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 58 13 4
        76 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4212 ordered_query0875
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0320_0892 :
    rowColumnCheck integerGrams directData pair0320 892 = true := by
  apply row_decoded_column integerGrams directData pair0320 pair0892
    892 pair_query0892.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair0892
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0320 pair0892
      4 62 14 59 0
      0 0 0 0
      pair_query0320.permutations pair_query0892.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0320 pair0892
        320 892 80 2 9 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0320 pair_query0892
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 14 59 62
        204 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0282 ordered_query4015
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 59 14 62
        156 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0327 ordered_query1000
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 14 59 4
        156 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4168 ordered_query3957
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 59 14 4
        204 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4213 ordered_query0942
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0320_0945 :
    rowColumnCheck integerGrams directData pair0320 945 = true := by
  apply row_decoded_column integerGrams directData pair0320 pair0945
    945 pair_query0945.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair0945
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0320 pair0945
      4 62 15 60 0
      0 0 0 0
      pair_query0320.permutations pair_query0945.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0320 pair0945
        320 945 80 2 9 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0320 pair_query0945
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 15 60 62
        196 2 20 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0283 ordered_query4082
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 60 15 62
        148 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0328 ordered_query1067
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 15 60 4
        148 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4169 ordered_query4024
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 60 15 4
        196 2 16 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4214 ordered_query1009
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0473 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0320_1285 :
    rowColumnCheck integerGrams directData pair0320 1285 = true := by
  apply row_decoded_column integerGrams directData pair0320 pair1285
    1285 pair_query1285.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair1285
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0320 pair1285
      4 62 22 64 0
      0 0 0 0
      pair_query0320.permutations pair_query1285.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0320 pair1285
        320 1285 80 2 9 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0320 pair_query1285
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 22 64 62
        70 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0290 ordered_query4350
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 64 22 62
        22 3 0 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0332 ordered_query1536
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 22 64 4
        22 3 9 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4176 ordered_query4292
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 64 22 4
        70 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4218 ordered_query1478
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0320_1573 :
    rowColumnCheck integerGrams directData pair0320 1573 = true := by
  apply row_decoded_column integerGrams directData pair0320 pair1573
    1573 pair_query1573.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair1573
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0320 pair1573
      4 62 29 65 0
      0 0 0 0
      pair_query0320.permutations pair_query1573.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0320 pair1573
        320 1573 80 2 9 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0320 pair_query1573
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 65 62
        102 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0297 ordered_query4417
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 65 29 62
        54 3 0 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0333 ordered_query2005
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 29 65 4
        54 3 9 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4183 ordered_query4359
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 65 29 4
        102 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4219 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0320_1812 :
    rowColumnCheck integerGrams directData pair0320 1812 = true := by
  apply row_decoded_column integerGrams directData pair0320 pair1812
    1812 pair_query1812.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair1812
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0320 pair1812
      4 62 36 66 0
      0 0 0 0
      pair_query0320.permutations pair_query1812.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0320 pair1812
        320 1812 80 2 9 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0320 pair_query1812
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 36 66 62
        100 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0304 ordered_query4484
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 66 36 62
        52 3 0 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0334 ordered_query2474
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 36 66 4
        52 3 9 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4190 ordered_query4426
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 66 36 4
        100 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4220 ordered_query2416
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0320_1829 :
    rowColumnCheck integerGrams directData pair0320 1829 = true := by
  apply row_decoded_column integerGrams directData pair0320 pair1829
    1829 pair_query1829.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair1829
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0320 pair1829
      4 62 37 53 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0320.permutations pair_query1829.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0320 pair1829
        320 1829 80 2 9 11 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0320 pair_query1829
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 53 62
        5 2 1 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0305 ordered_query3613
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 37 62
        85 2 8 20 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0321 ordered_query2541
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 37 53 4
        85 2 25 19 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query4191 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 53 37 4
        5 2 26 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query4207 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0320_1938 :
    rowColumnCheck integerGrams directData pair0320 1938 = true := by
  apply row_decoded_column integerGrams directData pair0320 pair1938
    1938 pair_query1938.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair1938
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0320 pair1938
      4 62 41 52 0
      0 0 0 0
      pair_query0320.permutations pair_query1938.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0320 pair1938
        320 1938 80 2 9 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0320 pair_query1938
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 52 62
        1 1 4 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query3546
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 52 41 62
        81 2 9 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0320 ordered_query2809
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 41 52 4
        81 2 26 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4195 ordered_query3488
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0746 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 52 41 4
        1 1 35 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4206 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1414 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0320_1962 :
    rowColumnCheck integerGrams directData pair0320 1962 = true := by
  apply row_decoded_column integerGrams directData pair0320 pair1962
    1962 pair_query1962.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair1962
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0320 pair1962
      4 62 42 51 0
      0 0 0 0
      pair_query0320.permutations pair_query1962.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0320 pair1962
        320 1962 80 2 9 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0320 pair_query1962
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 42 51 62
        65 2 9 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0310 ordered_query3479
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 42 62
        17 1 4 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query2876
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 42 51 4
        17 1 35 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4196 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 51 42 4
        65 2 26 18 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4205 ordered_query2818
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0746 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0320_1982 :
    rowColumnCheck integerGrams directData pair0320 1982 = true := by
  apply row_decoded_column integerGrams directData pair0320 pair1982
    1982 pair_query1982.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0320 pair1982
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0320 pair1982
      4 62 43 47 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0320.permutations pair_query1982.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0320 pair1982
        320 1982 80 2 9 10 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0320 pair_query1982
        holo_map080 holo_dim2 holo_nums2
        entry_holo2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 47 62
        69 2 8 20 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0311 ordered_query3211
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 43 62
        21 2 1 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0315 ordered_query2943
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 43 47 4
        21 2 26 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query4197 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 47 43 4
        69 2 25 19 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query4201 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_0321_0062 :
    rowColumnCheck integerGrams directData pair0321 62 = true := by
  apply row_decoded_column integerGrams directData pair0321 pair0062
    62 pair_query0062.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair0062
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0321 pair0062
      4 63 0 62 0
      0 0 0 0
      pair_query0321.permutations pair_query0062.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0321 pair0062
        321 62 84 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0321 pair_query0062
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 62 63
        4 1 10 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0268 ordered_query4217
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0429 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 62 0 63
        80 2 9 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0330 ordered_query0063
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 0 62 4
        80 2 17 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4221 ordered_query4158
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 62 0 4
        4 1 39 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4283 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1560 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0321_0321 :
    rowColumnCheck integerGrams directData pair0321 321 = true := by
  apply row_decoded_column integerGrams directData pair0321 pair0321
    321 pair_query0321.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair0321
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0321 pair0321
      4 63 4 63 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0321.permutations pair_query0321.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0321 pair0321
        321 321 84 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0321 pair_query0321
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 63 63
        0 0 4 63 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0331 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 63 4 63
        84 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0331 ordered_query0331
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 4 63 4
        84 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query4225 ordered_query4225
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 4 4
        0 0 63 4 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query4284 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4225 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0321_0557 :
    rowColumnCheck integerGrams directData pair0321 557 = true := by
  apply row_decoded_column integerGrams directData pair0321 pair0557
    557 pair_query0557.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair0557
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0321 pair0557
      4 63 8 57 0
      0 0 0 0
      pair_query0321.permutations pair_query0557.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0321 pair0557
        321 557 84 2 8 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0321 pair_query0557
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 57 63
        64 1 30 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0276 ordered_query3882
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 8 63
        20 2 1 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0325 ordered_query0599
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 8 57 4
        20 2 19 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4229 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 57 8 4
        64 1 19 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4278 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0780 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0321_0616 :
    rowColumnCheck integerGrams directData pair0321 616 = true := by
  apply row_decoded_column integerGrams directData pair0321 pair0616
    616 pair_query0616.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair0616
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0321 pair0616
      4 63 9 58 0
      0 0 0 0
      pair_query0321.permutations pair_query0616.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0321 pair0616
        321 616 84 2 8 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0321 pair_query0616
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 9 58 63
        72 2 24 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0277 ordered_query3949
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 58 9 63
        28 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0326 ordered_query0666
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 9 58 4
        28 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4230 ordered_query3890
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 58 9 4
        72 2 16 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4279 ordered_query0607
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0321_0674 :
    rowColumnCheck integerGrams directData pair0321 674 = true := by
  apply row_decoded_column integerGrams directData pair0321 pair0674
    674 pair_query0674.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair0674
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0321 pair0674
      4 63 10 59 0
      0 0 0 0
      pair_query0321.permutations pair_query0674.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0321 pair0674
        321 674 84 2 8 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0321 pair_query0674
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 10 59 63
        200 2 24 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0278 ordered_query4016
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 59 10 63
        156 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0327 ordered_query0733
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 10 59 4
        156 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4231 ordered_query3957
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 59 10 4
        200 2 16 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4280 ordered_query0674
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0321_0731 :
    rowColumnCheck integerGrams directData pair0321 731 = true := by
  apply row_decoded_column integerGrams directData pair0321 pair0731
    731 pair_query0731.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair0731
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0321 pair0731
      4 63 11 60 0
      0 0 0 0
      pair_query0321.permutations pair_query0731.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0321 pair0731
        321 731 84 2 8 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0321 pair_query0731
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 11 60 63
        192 2 24 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0279 ordered_query4083
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0679 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 60 11 63
        148 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0328 ordered_query0800
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 11 60 4
        148 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4232 ordered_query4024
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 60 11 4
        192 2 16 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4281 ordered_query0741
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0469 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0321_0787 :
    rowColumnCheck integerGrams directData pair0321 787 = true := by
  apply row_decoded_column integerGrams directData pair0321 pair0787
    787 pair_query0787.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair0787
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0321 pair0787
      4 63 12 61 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0321.permutations pair_query0787.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0321 pair0787
        321 787 84 2 8 9 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0321 pair_query0787
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 61 63
        68 1 20 29 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0280 ordered_query4150
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0829 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 12 63
        16 1 4 6 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query0867
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 12 61 4
        16 1 16 14 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query4233 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0654 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 61 12 4
        68 1 39 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query4282 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1590 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0321_1240 :
    rowColumnCheck integerGrams directData pair0321 1240 = true := by
  apply row_decoded_column integerGrams directData pair0321 pair1240
    1240 pair_query1240.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair1240
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0321 pair1240
      4 63 21 64 0
      0 0 0 0
      pair_query0321.permutations pair_query1240.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0321 pair1240
        321 1240 84 2 8 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0321 pair_query1240
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 21 64 63
        66 2 9 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0289 ordered_query4351
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 64 21 63
        22 3 0 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0332 ordered_query1470
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 21 64 4
        22 3 10 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4242 ordered_query4292
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 64 21 4
        66 2 7 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4285 ordered_query1411
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0321_1535 :
    rowColumnCheck integerGrams directData pair0321 1535 = true := by
  apply row_decoded_column integerGrams directData pair0321 pair1535
    1535 pair_query1535.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair1535
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0321 pair1535
      4 63 28 65 0
      0 0 0 0
      pair_query0321.permutations pair_query1535.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0321 pair1535
        321 1535 84 2 8 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0321 pair_query1535
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 65 63
        98 2 9 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0296 ordered_query4418
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 65 28 63
        54 3 0 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0333 ordered_query1939
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 28 65 4
        54 3 10 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4249 ordered_query4359
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 65 28 4
        98 2 7 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4286 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0321_1781 :
    rowColumnCheck integerGrams directData pair0321 1781 = true := by
  apply row_decoded_column integerGrams directData pair0321 pair1781
    1781 pair_query1781.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair1781
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0321 pair1781
      4 63 35 66 0
      0 0 0 0
      pair_query0321.permutations pair_query1781.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0321 pair1781
        321 1781 84 2 8 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0321 pair_query1781
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 35 66 63
        96 2 9 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0303 ordered_query4485
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 66 35 63
        52 3 0 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0334 ordered_query2408
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 35 66 4
        52 3 10 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4256 ordered_query4426
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 66 35 4
        96 2 7 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4287 ordered_query2349
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0321_1828 :
    rowColumnCheck integerGrams directData pair0321 1828 = true := by
  apply row_decoded_column integerGrams directData pair0321 pair1828
    1828 pair_query1828.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair1828
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0321 pair1828
      4 63 37 52 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0321.permutations pair_query1828.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0321 pair1828
        321 1828 84 2 8 11 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0321 pair_query1828
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 52 63
        5 2 1 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0305 ordered_query3547
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 52 37 63
        81 2 9 20 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0320 ordered_query2542
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 37 52 4
        81 2 25 18 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query4258 ordered_query3488
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0718 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 52 37 4
        5 2 27 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query4273 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0321_1939 :
    rowColumnCheck integerGrams directData pair0321 1939 = true := by
  apply row_decoded_column integerGrams directData pair0321 pair1939
    1939 pair_query1939.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair1939
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0321 pair1939
      4 63 41 53 0
      0 0 0 0
      pair_query0321.permutations pair_query1939.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0321 pair1939
        321 1939 84 2 8 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0321 pair_query1939
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 53 63
        1 1 4 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query3614
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 41 63
        85 2 8 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0321 ordered_query2810
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 41 53 4
        85 2 27 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4262 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 53 41 4
        1 1 36 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4274 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1454 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0321_1958 :
    rowColumnCheck integerGrams directData pair0321 1958 = true := by
  apply row_decoded_column integerGrams directData pair0321 pair1958
    1958 pair_query1958.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair1958
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0321 pair1958
      4 63 42 47 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query0321.permutations pair_query1958.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0321 pair1958
        321 1958 84 2 8 10 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0321 pair_query1958
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 42 47 63
        65 2 9 20 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0310 ordered_query3212
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 42 63
        21 2 1 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0315 ordered_query2877
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 42 47 4
        21 2 27 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query4263 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 47 42 4
        65 2 25 18 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query4268 ordered_query2818
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0718 (by decide +kernel))
  · exact scalar030_01

theorem coefficient_0321_1986 :
    rowColumnCheck integerGrams directData pair0321 1986 = true := by
  apply row_decoded_column integerGrams directData pair0321 pair1986
    1986 pair_query1986.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0321 pair1986
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0321 pair1986
      4 63 43 51 0
      0 0 0 0
      pair_query0321.permutations pair_query1986.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0321 pair1986
        321 1986 84 2 8 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0321 pair_query1986
        holo_map084 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 51 63
        69 2 8 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0311 ordered_query3480
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 43 63
        17 1 4 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query2944
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 43 51 4
        17 1 36 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4264 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1454 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 51 43 4
        69 2 27 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4272 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0322_0322 :
    rowColumnCheck integerGrams directData pair0322 322 = true := by
  apply row_decoded_column integerGrams directData pair0322 pair0322
    322 pair_query0322.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0322 pair0322
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0322 pair0322
      4 64 4 64 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0322.permutations pair_query0322.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0322 pair0322
        322 322 22 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0322 pair_query0322
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 64 64
        0 0 4 64 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query4352
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0332 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 64 4 64
        22 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0332 ordered_query0332
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 4 64 4
        22 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4292 ordered_query4292
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 64 4 4
        0 0 64 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4352 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4292 (by decide +kernel))
  · exact scalar030_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0322_0997 :
    rowColumnCheck integerGrams directData pair0322 997 = true := by
  apply row_decoded_column integerGrams directData pair0322 pair0997
    997 pair_query0997.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0322 pair0997
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0322 pair0997
      4 64 16 61 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0322.permutations pair_query0997.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0322 pair0997
        322 997 22 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0322 pair_query0997
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 16 61 64
        6 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0284 ordered_query4151
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 16 64
        16 1 4 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query1136
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 16 61 4
        16 1 17 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4304 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0694 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 61 16 4
        6 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4349 ordered_query1076
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0322_1187 :
    rowColumnCheck integerGrams directData pair0322 1187 = true := by
  apply row_decoded_column integerGrams directData pair0322 pair1187
    1187 pair_query1187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0322 pair1187
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0322 pair1187
      4 64 20 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0322.permutations pair_query1187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0322 pair1187
        322 1187 22 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0322 pair_query1187
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 57 64
        2 1 4 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query3883
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 20 64
        20 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0325 ordered_query1404
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 20 57 4
        20 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4308 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 57 20 4
        2 1 19 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4345 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0774 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0322_1239 :
    rowColumnCheck integerGrams directData pair0322 1239 = true := by
  apply row_decoded_column integerGrams directData pair0322 pair1239
    1239 pair_query1239.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0322 pair1239
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0322 pair1239
      4 64 21 63 0
      0 0 0 0
      pair_query0322.permutations pair_query1239.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0322 pair1239
        322 1239 22 3 0 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0322 pair_query1239
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 21 63 64
        66 2 9 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0289 ordered_query4285
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 63 21 64
        84 2 8 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0331 ordered_query1471
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 21 63 4
        84 2 14 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4309 ordered_query4225
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 63 21 4
        66 2 16 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4351 ordered_query1411
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0322_1283 :
    rowColumnCheck integerGrams directData pair0322 1283 = true := by
  apply row_decoded_column integerGrams directData pair0322 pair1283
    1283 pair_query1283.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0322 pair1283
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0322 pair1283
      4 64 22 62 0
      0 0 0 0
      pair_query0322.permutations pair_query1283.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0322 pair1283
        322 1283 22 3 0 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0322 pair_query1283
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 22 62 64
        70 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0290 ordered_query4218
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 62 22 64
        80 2 9 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0330 ordered_query1538
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 22 62 4
        80 2 14 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4310 ordered_query4158
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 62 22 4
        70 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4350 ordered_query1478
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0322_1497 :
    rowColumnCheck integerGrams directData pair0322 1497 = true := by
  apply row_decoded_column integerGrams directData pair0322 pair1497
    1497 pair_query1497.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0322 pair1497
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0322 pair1497
      4 64 27 66 0
      0 0 0 0
      pair_query0322.permutations pair_query1497.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0322 pair1497
        322 1497 22 3 0 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0322 pair_query1497
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 66 64
        34 1 4 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query4486
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 66 27 64
        52 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0334 ordered_query1873
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 27 66 4
        52 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4315 ordered_query4426
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 66 27 4
        34 1 29 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4354 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1174 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0322_1748 :
    rowColumnCheck integerGrams directData pair0322 1748 = true := by
  apply row_decoded_column integerGrams directData pair0322 pair1748
    1748 pair_query1748.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0322 pair1748
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0322 pair1748
      4 64 34 65 0
      0 0 0 0
      pair_query0322.permutations pair_query1748.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0322 pair1748
        322 1748 22 3 0 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0322 pair_query1748
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 65 64
        32 1 4 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query4419
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 65 34 64
        54 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0333 ordered_query2342
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 34 65 4
        54 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4322 ordered_query4359
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 65 34 4
        32 1 39 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4353 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1574 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0322_1940 :
    rowColumnCheck integerGrams directData pair0322 1940 = true := by
  apply row_decoded_column integerGrams directData pair0322 pair1940
    1940 pair_query1940.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0322 pair1940
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0322 pair1940
      4 64 41 54 0
      0 0 0 0
      pair_query0322.permutations pair_query1940.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0322 pair1940
        322 1940 22 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0322 pair_query1940
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 54 64
        1 1 4 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query3682
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 54 41 64
        23 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0322 ordered_query2811
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 41 54 4
        23 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4329 ordered_query3622
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 54 41 4
        1 1 37 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4342 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1494 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0322_2009 :
    rowColumnCheck integerGrams directData pair0322 2009 = true := by
  apply row_decoded_column integerGrams directData pair0322 pair2009
    2009 pair_query2009.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0322 pair2009
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0322 pair2009
      4 64 44 51 0
      0 0 0 0
      pair_query0322.permutations pair_query2009.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0322 pair2009
        322 2009 22 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0322 pair_query2009
        holo_map022 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 44 51 64
        7 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0312 ordered_query3481
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 44 64
        17 1 4 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query3012
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 44 51 4
        17 1 37 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4332 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 64 51 44 4
        7 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4339 ordered_query2952
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0323_0323 :
    rowColumnCheck integerGrams directData pair0323 323 = true := by
  apply row_decoded_column integerGrams directData pair0323 pair0323
    323 pair_query0323.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0323 pair0323
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0323 pair0323
      4 65 4 65 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0323.permutations pair_query0323.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0323 pair0323
        323 323 54 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0323 pair_query0323
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 65 65
        0 0 4 65 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query4420
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0333 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 65 4 65
        54 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0333 ordered_query0333
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 4 65 4
        54 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4359 ordered_query4359
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 65 4 4
        0 0 65 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4420 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4359 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0323_1196 :
    rowColumnCheck integerGrams directData pair0323 1196 = true := by
  apply row_decoded_column integerGrams directData pair0323 pair1196
    1196 pair_query1196.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0323 pair1196
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0323 pair1196
      4 65 20 66 0
      0 0 0 0
      pair_query0323.permutations pair_query1196.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0323 pair1196
        323 1196 54 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0323 pair_query1196
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 66 65
        2 1 4 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query4487
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 66 20 65
        52 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0334 ordered_query1405
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 20 66 4
        52 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4375 ordered_query4426
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 66 20 4
        2 1 29 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4421 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1174 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0323_1326 :
    rowColumnCheck integerGrams directData pair0323 1326 = true := by
  apply row_decoded_column integerGrams directData pair0323 pair1326
    1326 pair_query1326.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0323 pair1326
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0323 pair1326
      4 65 23 61 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0323.permutations pair_query1326.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0323 pair1326
        323 1326 54 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0323 pair_query1326
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 61 65
        38 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0291 ordered_query4152
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 23 65
        16 1 4 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query1606
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 23 61 4
        16 1 18 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4378 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0734 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 61 23 4
        38 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4416 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0323_1488 :
    rowColumnCheck integerGrams directData pair0323 1488 = true := by
  apply row_decoded_column integerGrams directData pair0323 pair1488
    1488 pair_query1488.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0323 pair1488
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0323 pair1488
      4 65 27 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0323.permutations pair_query1488.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0323 pair1488
        323 1488 54 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0323 pair_query1488
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 57 65
        34 1 4 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query3884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 27 65
        20 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0325 ordered_query1874
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 27 57 4
        20 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4382 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 57 27 4
        34 1 19 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4412 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0774 (by decide +kernel))
  · exact scalar030_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0323_1533 :
    rowColumnCheck integerGrams directData pair0323 1533 = true := by
  apply row_decoded_column integerGrams directData pair0323 pair1533
    1533 pair_query1533.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0323 pair1533
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0323 pair1533
      4 65 28 63 0
      0 0 0 0
      pair_query0323.permutations pair_query1533.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0323 pair1533
        323 1533 54 3 0 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0323 pair_query1533
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 63 65
        98 2 9 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0296 ordered_query4286
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 63 28 65
        84 2 8 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0331 ordered_query1941
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 28 63 4
        84 2 15 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4383 ordered_query4225
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 63 28 4
        98 2 16 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4418 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0323_1570 :
    rowColumnCheck integerGrams directData pair0323 1570 = true := by
  apply row_decoded_column integerGrams directData pair0323 pair1570
    1570 pair_query1570.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0323 pair1570
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0323 pair1570
      4 65 29 62 0
      0 0 0 0
      pair_query0323.permutations pair_query1570.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0323 pair1570
        323 1570 54 3 0 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0323 pair_query1570
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 62 65
        102 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0297 ordered_query4219
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 62 29 65
        80 2 9 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0330 ordered_query2008
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 29 62 4
        80 2 15 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4384 ordered_query4158
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 62 29 4
        102 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4417 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0323_1747 :
    rowColumnCheck integerGrams directData pair0323 1747 = true := by
  apply row_decoded_column integerGrams directData pair0323 pair1747
    1747 pair_query1747.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0323 pair1747
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0323 pair1747
      4 65 34 64 0
      0 0 0 0
      pair_query0323.permutations pair_query1747.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0323 pair1747
        323 1747 54 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0323 pair_query1747
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 64 65
        32 1 4 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query4353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 64 34 65
        22 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0332 ordered_query2343
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 34 64 4
        22 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4389 ordered_query4292
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 64 34 4
        32 1 29 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4419 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1174 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0323_1941 :
    rowColumnCheck integerGrams directData pair0323 1941 = true := by
  apply row_decoded_column integerGrams directData pair0323 pair1941
    1941 pair_query1941.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0323 pair1941
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0323 pair1941
      4 65 41 55 0
      0 0 0 0
      pair_query0323.permutations pair_query1941.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0323 pair1941
        323 1941 54 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0323 pair_query1941
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 55 65
        1 1 4 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query3750
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 55 41 65
        55 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0323 ordered_query2812
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 41 55 4
        55 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4396 ordered_query3689
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 55 41 4
        1 1 38 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4410 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1534 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0323_2031 :
    rowColumnCheck integerGrams directData pair0323 2031 = true := by
  apply row_decoded_column integerGrams directData pair0323 pair2031
    2031 pair_query2031.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0323 pair2031
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0323 pair2031
      4 65 45 51 0
      0 0 0 0
      pair_query0323.permutations pair_query2031.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0323 pair2031
        323 2031 54 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0323 pair_query2031
        holo_map054 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 45 51 65
        39 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0313 ordered_query3482
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 45 65
        17 1 4 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query3080
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 45 51 4
        17 1 38 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4400 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 65 51 45 4
        39 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4406 ordered_query3019
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0324_0324 :
    rowColumnCheck integerGrams directData pair0324 324 = true := by
  apply row_decoded_column integerGrams directData pair0324 pair0324
    324 pair_query0324.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0324 pair0324
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0324 pair0324
      4 66 4 66 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0324.permutations pair_query0324.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0324 pair0324
        324 324 52 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0324 pair_query0324
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 66 66
        0 0 4 66 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query4488
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0334 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 66 4 66
        52 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0334 ordered_query0334
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 4 66 4
        52 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query4426 ordered_query4426
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 66 4 4
        0 0 66 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query4488 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4426 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0324_1195 :
    rowColumnCheck integerGrams directData pair0324 1195 = true := by
  apply row_decoded_column integerGrams directData pair0324 pair1195
    1195 pair_query1195.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0324 pair1195
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0324 pair1195
      4 66 20 65 0
      0 0 0 0
      pair_query0324.permutations pair_query1195.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0324 pair1195
        324 1195 52 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0324 pair_query1195
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 65 66
        2 1 4 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query4421
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 65 20 66
        54 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0333 ordered_query1406
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 20 65 4
        54 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4442 ordered_query4359
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 65 20 4
        2 1 39 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4487 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1574 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0324_1495 :
    rowColumnCheck integerGrams directData pair0324 1495 = true := by
  apply row_decoded_column integerGrams directData pair0324 pair1495
    1495 pair_query1495.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0324 pair1495
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0324 pair1495
      4 66 27 64 0
      0 0 0 0
      pair_query0324.permutations pair_query1495.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0324 pair1495
        324 1495 52 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0324 pair_query1495
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 64 66
        34 1 4 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query4354
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 64 27 66
        22 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0332 ordered_query1875
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 27 64 4
        22 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4449 ordered_query4292
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 64 27 4
        34 1 39 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4486 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1574 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0324_1606 :
    rowColumnCheck integerGrams directData pair0324 1606 = true := by
  apply row_decoded_column integerGrams directData pair0324 pair1606
    1606 pair_query1606.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0324 pair1606
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0324 pair1606
      4 66 30 61 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0324.permutations pair_query1606.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0324 pair1606
        324 1606 52 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0324 pair_query1606
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 30 61 66
        36 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0298 ordered_query4153
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 30 66
        16 1 4 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query2076
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 30 61 4
        16 1 19 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4452 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0774 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 61 30 4
        36 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4483 ordered_query2014
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0324_1740 :
    rowColumnCheck integerGrams directData pair0324 1740 = true := by
  apply row_decoded_column integerGrams directData pair0324 pair1740
    1740 pair_query1740.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0324 pair1740
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0324 pair1740
      4 66 34 57 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0324.permutations pair_query1740.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0324 pair1740
        324 1740 52 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0324 pair_query1740
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 57 66
        32 1 4 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query3885
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 34 66
        20 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0325 ordered_query2344
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 34 57 4
        20 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query4456 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 57 34 4
        32 1 19 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query4479 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0774 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0324_1778 :
    rowColumnCheck integerGrams directData pair0324 1778 = true := by
  apply row_decoded_column integerGrams directData pair0324 pair1778
    1778 pair_query1778.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0324 pair1778
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0324 pair1778
      4 66 35 63 0
      0 0 0 0
      pair_query0324.permutations pair_query1778.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0324 pair1778
        324 1778 52 3 0 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0324 pair_query1778
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 35 63 66
        96 2 9 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0303 ordered_query4287
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 63 35 66
        84 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0331 ordered_query2411
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 35 63 4
        84 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4457 ordered_query4225
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 63 35 4
        96 2 16 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4485 ordered_query2349
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0324_1808 :
    rowColumnCheck integerGrams directData pair0324 1808 = true := by
  apply row_decoded_column integerGrams directData pair0324 pair1808
    1808 pair_query1808.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0324 pair1808
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0324 pair1808
      4 66 36 62 0
      0 0 0 0
      pair_query0324.permutations pair_query1808.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0324 pair1808
        324 1808 52 3 0 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0324 pair_query1808
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 36 62 66
        100 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0304 ordered_query4220
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 62 36 66
        80 2 9 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0330 ordered_query2478
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 36 62 4
        80 2 16 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4458 ordered_query4158
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 62 36 4
        100 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4484 ordered_query2416
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0324_1942 :
    rowColumnCheck integerGrams directData pair0324 1942 = true := by
  apply row_decoded_column integerGrams directData pair0324 pair1942
    1942 pair_query1942.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0324 pair1942
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0324 pair1942
      4 66 41 56 0
      0 0 0 0
      pair_query0324.permutations pair_query1942.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0324 pair1942
        324 1942 52 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0324 pair_query1942
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 56 66
        1 1 4 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query3818
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 56 41 66
        53 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0324 ordered_query2813
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 41 56 4
        53 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4463 ordered_query3756
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 56 41 4
        1 1 39 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4478 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1574 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0324_2052 :
    rowColumnCheck integerGrams directData pair0324 2052 = true := by
  apply row_decoded_column integerGrams directData pair0324 pair2052
    2052 pair_query2052.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0324 pair2052
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0324 pair2052
      4 66 46 51 0
      0 0 0 0
      pair_query0324.permutations pair_query2052.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0324 pair2052
        324 2052 52 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0324 pair_query2052
        holo_map052 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 46 51 66
        37 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0314 ordered_query3483
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 46 66
        17 1 4 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query3148
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 46 51 4
        17 1 39 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4468 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 66 51 46 4
        37 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4473 ordered_query3086
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
