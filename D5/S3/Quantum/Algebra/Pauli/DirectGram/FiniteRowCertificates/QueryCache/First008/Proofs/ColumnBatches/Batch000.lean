/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/ColumnBatches/Batch000.coefficient_0508_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Ordered015Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First016.Ordered016Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Entries021Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.MapsAndSupport021
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.MapsAndSupport028
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Pairs028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Pairs028Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Entries057Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Scalars057
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Pairs060Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Pairs062Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0508_0000 :
    rowColumnCheck integerGrams directData pair0508 0 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0000
    23865452385123749400000000000 0 1
    ((-44381389078002267847331178480) + 20515936692878518447331178480)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0000
      8 8 0 0 (-44381389078002267847331178480)
      20515936692878518447331178480
      pair_query0508.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0000
        508 0 0 0 8 0 67
        1 1 (-44381389078002267847331178480) (-44381389078002267847331178480)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0536 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 0 8
        68 1 10 0 40
        1 1 20515936692878518447331178480 20515936692878518447331178480 IntegerQuarticData.mixed1
        ordered_query0536 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0400 (by decide +kernel))
  · exact scalar057_02

theorem coefficient_0508_0067 :
    rowColumnCheck integerGrams directData pair0508 67 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0067
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0067
      8 8 1 1 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0508.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0067
        508 67 0 0 8 1 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0537 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 1 8
        76 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0537 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0508_0133 :
    rowColumnCheck integerGrams directData pair0508 133 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0133
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0133
      8 8 2 2 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0508.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0133
        508 133 0 0 8 2 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0538 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 2 8
        204 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0538 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0508_0198 :
    rowColumnCheck integerGrams directData pair0508 198 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0198
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0198
      8 8 3 3 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0508.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0198
        508 198 0 0 8 3 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0539 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 3 8
        196 2 10 1 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0539 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0281 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0508_0262 :
    rowColumnCheck integerGrams directData pair0508 262 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0262
    23865452385123749400000000000 0 (-1)
    (25832553173654386402598133240 + (-1967100788530637002598133240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0262
      8 8 4 4 25832553173654386402598133240
      (-1967100788530637002598133240)
      pair_query0508.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0262
        508 262 0 0 8 4 67
        1 1 25832553173654386402598133240 25832553173654386402598133240
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0540 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 4 8
        64 1 20 30 40
        (-1) (-1) (-1967100788530637002598133240) (-1967100788530637002598133240) IntegerQuarticData.mixed1
        ordered_query0540 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0830 (by decide +kernel))
  · exact scalar057_00

theorem coefficient_0508_0325 :
    rowColumnCheck integerGrams directData pair0508 325 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0325
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0325
      8 8 5 5 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0325
        508 325 0 0 8 5 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 5 8
        72 2 20 25 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0541 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_0387 :
    rowColumnCheck integerGrams directData pair0508 387 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0387
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0387
      8 8 6 6 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0387
        508 387 0 0 8 6 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 6 8
        200 2 20 25 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0542 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_0448 :
    rowColumnCheck integerGrams directData pair0508 448 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0448
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0448
      8 8 7 7 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0448
        508 448 0 0 8 7 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0543 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 7 8
        192 2 20 25 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0543 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_0508 :
    rowColumnCheck integerGrams directData pair0508 508 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0508
    23865452385123749400000000000 8 1
    (92080178665131936392628204690 + 74977988030734309407371795310)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0508
      8 8 8 8 92080178665131936392628204690
      74977988030734309407371795310
      pair_query0508.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0508
        508 508 0 0 8 8 67
        1 1 92080178665131936392628204690 92080178665131936392628204690
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0544 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 8 8
        0 0 8 8 67
        1 1 74977988030734309407371795310 74977988030734309407371795310 IntegerQuarticData.mixed0
        ordered_query0544 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0544 (by decide +kernel))
  · exact scalar057_07

theorem coefficient_0508_0567 :
    rowColumnCheck integerGrams directData pair0508 567 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0567
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0567
      8 8 9 9 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0508.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0567
        508 567 0 0 8 9 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0545 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 9 8
        8 1 2 12 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0545 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0092 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0508_0625 :
    rowColumnCheck integerGrams directData pair0508 625 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0625
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0625
      8 8 10 10 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0508.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0625
        508 625 0 0 8 10 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 10 8
        136 1 2 12 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0546 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0092 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0508_0682 :
    rowColumnCheck integerGrams directData pair0508 682 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0682
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0682
      8 8 11 11 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0508.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0682
        508 682 0 0 8 11 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0547 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 11 8
        128 1 2 12 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0547 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0092 (by decide +kernel))
  · exact scalar065_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0508_0738 :
    rowColumnCheck integerGrams directData pair0508 738 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0738
    23865452385123749400000000000 0 (-1)
    (25832553173654386402598133240 + (-1967100788530637002598133240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0738
      8 8 12 12 25832553173654386402598133240
      (-1967100788530637002598133240)
      pair_query0508.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0738
        508 738 0 0 8 12 67
        1 1 25832553173654386402598133240 25832553173654386402598133240
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0548 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 12 8
        4 1 20 30 40
        1 1 (-1967100788530637002598133240) (-1967100788530637002598133240) IntegerQuarticData.mixed1
        ordered_query0548 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0830 (by decide +kernel))
  · exact scalar057_00

theorem coefficient_0508_0793 :
    rowColumnCheck integerGrams directData pair0508 793 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0793
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0793
      8 8 13 13 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0793
        508 793 0 0 8 13 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0549 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 13 8
        12 2 20 25 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0549 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_0847 :
    rowColumnCheck integerGrams directData pair0508 847 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0847
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0847
      8 8 14 14 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0847
        508 847 0 0 8 14 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 14 8
        140 2 20 25 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0550 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_0900 :
    rowColumnCheck integerGrams directData pair0508 900 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0900
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0900
      8 8 15 15 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0900
        508 900 0 0 8 15 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 15 8
        132 2 20 25 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0551 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0585 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_0952 :
    rowColumnCheck integerGrams directData pair0508 952 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair0952
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair0952
      8 8 16 16 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0508.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair0952
        508 952 0 0 8 16 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 16 8
        70 2 1 10 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0552 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0038 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0508_1003 :
    rowColumnCheck integerGrams directData pair0508 1003 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1003
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1003
      8 8 17 17 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1003
        508 1003 0 0 8 17 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 17 17 8
        78 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0553 ordered_query1147
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_1053 :
    rowColumnCheck integerGrams directData pair0508 1053 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1053
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1053
      8 8 18 18 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1053
        508 1053 0 0 8 18 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 18 18 8
        206 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0554 ordered_query1214
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_1102 :
    rowColumnCheck integerGrams directData pair0508 1102 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1102
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1102
      8 8 19 19 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1102
        508 1102 0 0 8 19 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 19 19 8
        198 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0555 ordered_query1281
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_1150 :
    rowColumnCheck integerGrams directData pair0508 1150 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1150
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1150
      8 8 20 20 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1150
        508 1150 0 0 8 20 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 20 8
        66 2 8 19 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_1197 :
    rowColumnCheck integerGrams directData pair0508 1197 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1197
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1197
      8 8 21 21 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0508.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1197
        508 1197 0 0 8 21 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 21 8
        2 1 5 15 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0557 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0215 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0508_1243 :
    rowColumnCheck integerGrams directData pair0508 1243 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1243
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1243
      8 8 22 22 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1243
        508 1243 0 0 8 22 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 22 8
        6 2 8 19 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0558 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_1288 :
    rowColumnCheck integerGrams directData pair0508 1288 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1288
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1288
      8 8 23 23 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0508.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1288
        508 1288 0 0 8 23 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 23 23 8
        102 2 1 10 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0559 ordered_query1549
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0038 (by decide +kernel))
  · exact scalar057_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0508_1332 :
    rowColumnCheck integerGrams directData pair0508 1332 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1332
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1332
      8 8 24 24 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1332
        508 1332 0 0 8 24 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 24 24 8
        110 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0560 ordered_query1616
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_1375 :
    rowColumnCheck integerGrams directData pair0508 1375 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1375
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1375
      8 8 25 25 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1375
        508 1375 0 0 8 25 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 25 25 8
        238 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0561 ordered_query1683
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_1417 :
    rowColumnCheck integerGrams directData pair0508 1417 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1417
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1417
      8 8 26 26 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1417
        508 1417 0 0 8 26 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 26 26 8
        230 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0562 ordered_query1750
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_1458 :
    rowColumnCheck integerGrams directData pair0508 1458 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1458
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1458
      8 8 27 27 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1458
        508 1458 0 0 8 27 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 27 8
        98 2 8 19 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_1498 :
    rowColumnCheck integerGrams directData pair0508 1498 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1498
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1498
      8 8 28 28 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0508.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1498
        508 1498 0 0 8 28 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 28 8
        34 1 5 15 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0564 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0215 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0508_1537 :
    rowColumnCheck integerGrams directData pair0508 1537 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1537
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1537
      8 8 29 29 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1537
        508 1537 0 0 8 29 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 29 29 8
        38 2 8 19 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0565 ordered_query1951
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_1575 :
    rowColumnCheck integerGrams directData pair0508 1575 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1575
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1575
      8 8 30 30 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0508.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1575
        508 1575 0 0 8 30 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 30 30 8
        100 2 1 10 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0566 ordered_query2018
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0038 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0508_1612 :
    rowColumnCheck integerGrams directData pair0508 1612 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1612
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1612
      8 8 31 31 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1612
        508 1612 0 0 8 31 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 31 31 8
        108 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0567 ordered_query2085
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_1648 :
    rowColumnCheck integerGrams directData pair0508 1648 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1648
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1648
      8 8 32 32 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1648
        508 1648 0 0 8 32 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 32 32 8
        236 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0568 ordered_query2152
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_1683 :
    rowColumnCheck integerGrams directData pair0508 1683 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1683
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1683
      8 8 33 33 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1683
        508 1683 0 0 8 33 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 33 33 8
        228 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0569 ordered_query2219
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_1717 :
    rowColumnCheck integerGrams directData pair0508 1717 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1717
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1717
      8 8 34 34 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1717
        508 1717 0 0 8 34 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0570 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 34 8
        96 2 8 19 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_1750 :
    rowColumnCheck integerGrams directData pair0508 1750 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1750
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1750
      8 8 35 35 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0508.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1750
        508 1750 0 0 8 35 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 35 8
        32 1 5 15 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0571 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0215 (by decide +kernel))
  · exact scalar065_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0508_1782 :
    rowColumnCheck integerGrams directData pair0508 1782 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1782
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1782
      8 8 36 36 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1782
        508 1782 0 0 8 36 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 36 36 8
        36 2 8 19 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0572 ordered_query2420
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_1813 :
    rowColumnCheck integerGrams directData pair0508 1813 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1813
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1813
      8 8 37 37 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0508.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1813
        508 1813 0 0 8 37 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 37 37 8
        69 2 1 10 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0573 ordered_query2487
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0038 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0508_1843 :
    rowColumnCheck integerGrams directData pair0508 1843 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1843
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1843
      8 8 38 38 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1843
        508 1843 0 0 8 38 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 38 38 8
        77 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0574 ordered_query2554
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_1872 :
    rowColumnCheck integerGrams directData pair0508 1872 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1872
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1872
      8 8 39 39 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1872
        508 1872 0 0 8 39 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 39 39 8
        205 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0575 ordered_query2621
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_1900 :
    rowColumnCheck integerGrams directData pair0508 1900 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1900
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1900
      8 8 40 40 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1900
        508 1900 0 0 8 40 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 40 40 8
        197 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0576 ordered_query2688
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_1927 :
    rowColumnCheck integerGrams directData pair0508 1927 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1927
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1927
      8 8 41 41 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1927
        508 1927 0 0 8 41 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0577 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 41 41 8
        65 2 8 19 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0577 ordered_query2755
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_1953 :
    rowColumnCheck integerGrams directData pair0508 1953 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1953
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1953
      8 8 42 42 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0508.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1953
        508 1953 0 0 8 42 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0578 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 42 42 8
        1 1 5 15 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0578 ordered_query2822
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0215 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0508_1978 :
    rowColumnCheck integerGrams directData pair0508 1978 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair1978
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair1978
      8 8 43 43 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair1978
        508 1978 0 0 8 43 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 43 43 8
        5 2 8 19 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0579 ordered_query2889
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_2002 :
    rowColumnCheck integerGrams directData pair0508 2002 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2002
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2002
      8 8 44 44 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2002
        508 2002 0 0 8 44 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 44 44 8
        71 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0580 ordered_query2956
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2025 :
    rowColumnCheck integerGrams directData pair0508 2025 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2025
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2025
      8 8 45 45 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2025
        508 2025 0 0 8 45 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 45 45 8
        103 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0581 ordered_query3023
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2047 :
    rowColumnCheck integerGrams directData pair0508 2047 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2047
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2047
      8 8 46 46 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2047
        508 2047 0 0 8 46 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 46 46 8
        101 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0582 ordered_query3090
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2068 :
    rowColumnCheck integerGrams directData pair0508 2068 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2068
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2068
      8 8 47 47 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0508.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2068
        508 2068 0 0 8 47 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 47 47 8
        85 2 1 10 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0583 ordered_query3157
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0038 (by decide +kernel))
  · exact scalar057_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0508_2088 :
    rowColumnCheck integerGrams directData pair0508 2088 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2088
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2088
      8 8 48 48 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2088
        508 2088 0 0 8 48 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 48 48 8
        93 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0584 ordered_query3224
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2107 :
    rowColumnCheck integerGrams directData pair0508 2107 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2107
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2107
      8 8 49 49 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2107
        508 2107 0 0 8 49 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0585 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 49 49 8
        221 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0585 ordered_query3291
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2125 :
    rowColumnCheck integerGrams directData pair0508 2125 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2125
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2125
      8 8 50 50 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2125
        508 2125 0 0 8 50 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 50 50 8
        213 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0586 ordered_query3358
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2142 :
    rowColumnCheck integerGrams directData pair0508 2142 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2142
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2142
      8 8 51 51 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2142
        508 2142 0 0 8 51 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 51 51 8
        81 2 8 19 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0587 ordered_query3425
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_2158 :
    rowColumnCheck integerGrams directData pair0508 2158 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2158
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2158
      8 8 52 52 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0508.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2158
        508 2158 0 0 8 52 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0588 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 52 8
        17 1 5 15 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0588 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0215 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0508_2173 :
    rowColumnCheck integerGrams directData pair0508 2173 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2173
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2173
      8 8 53 53 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2173
        508 2173 0 0 8 53 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 53 53 8
        21 2 8 19 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0589 ordered_query3559
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_2187 :
    rowColumnCheck integerGrams directData pair0508 2187 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2187
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2187
      8 8 54 54 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2187
        508 2187 0 0 8 54 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0590 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 54 54 8
        87 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0590 ordered_query3626
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2200 :
    rowColumnCheck integerGrams directData pair0508 2200 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2200
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2200
      8 8 55 55 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2200
        508 2200 0 0 8 55 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0591 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 55 55 8
        119 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0591 ordered_query3693
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2212 :
    rowColumnCheck integerGrams directData pair0508 2212 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2212
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2212
      8 8 56 56 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2212
        508 2212 0 0 8 56 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0592 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 56 56 8
        117 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0592 ordered_query3760
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2223 :
    rowColumnCheck integerGrams directData pair0508 2223 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2223
    23865452385123749400000000000 0 1
    (26844206914497261519549203976 + (-50709659299621010919549203976))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2223
      8 8 57 57 26844206914497261519549203976
      (-50709659299621010919549203976)
      pair_query0508.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2223
        508 2223 0 0 8 57 67
        1 1 26844206914497261519549203976 26844206914497261519549203976
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0593 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 57 57 8
        84 2 1 10 28
        1 1 (-50709659299621010919549203976) (-50709659299621010919549203976) IntegerQuarticData.mixed2
        ordered_query0593 ordered_query3827
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0038 (by decide +kernel))
  · exact scalar057_03

theorem coefficient_0508_2233 :
    rowColumnCheck integerGrams directData pair0508 2233 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2233
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2233
      8 8 58 58 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2233
        508 2233 0 0 8 58 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0594 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 58 58 8
        92 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0594 ordered_query3894
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2242 :
    rowColumnCheck integerGrams directData pair0508 2242 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2242
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2242
      8 8 59 59 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2242
        508 2242 0 0 8 59 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 59 59 8
        220 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0595 ordered_query3961
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0508_2250 :
    rowColumnCheck integerGrams directData pair0508 2250 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2250
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2250
      8 8 60 60 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2250
        508 2250 0 0 8 60 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 60 60 8
        212 3 1 8 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0596 ordered_query4028
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0026 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2257 :
    rowColumnCheck integerGrams directData pair0508 2257 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2257
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2257
      8 8 61 61 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2257
        508 2257 0 0 8 61 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0597 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 61 8
        80 2 8 19 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0597 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_2263 :
    rowColumnCheck integerGrams directData pair0508 2263 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2263
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2263
      8 8 62 62 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0508.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2263
        508 2263 0 0 8 62 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 62 8
        16 1 5 15 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0598 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0215 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0508_2268 :
    rowColumnCheck integerGrams directData pair0508 2268 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2268
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2268
      8 8 63 63 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0508.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2268
        508 2268 0 0 8 63 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 63 8
        20 2 8 19 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0599 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0243 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0508_2272 :
    rowColumnCheck integerGrams directData pair0508 2272 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2272
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2272
      8 8 64 64 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2272
        508 2272 0 0 8 64 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0600 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 64 64 8
        86 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0600 ordered_query4296
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2275 :
    rowColumnCheck integerGrams directData pair0508 2275 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2275
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2275
      8 8 65 65 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2275
        508 2275 0 0 8 65 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0601 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 65 65 8
        118 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0601 ordered_query4363
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0508_2277 :
    rowColumnCheck integerGrams directData pair0508 2277 = true := by
  apply row_decoded_column integerGrams directData pair0508 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0508 pair2277
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0508 pair2277
      8 8 66 66 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0508.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0508 pair2277
        508 2277 0 0 8 66 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0508 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0602 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 66 66 8
        116 3 0 11 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0602 ordered_query4430
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0011 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0509_0001 :
    rowColumnCheck integerGrams directData pair0509 1 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair0001
    1 pair_query0001.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair0001
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair0001
      8 9 0 1 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0509.permutations pair_query0001.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair0001
        509 1 8 1 2 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query0001
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 1 9
        68 1 10 1 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0536 ordered_query0076
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0401 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 0 9
        76 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0537 ordered_query0009
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 0 1 8
        76 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0603 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 1 0 8
        68 1 11 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query0604 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0440 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0509_0134 :
    rowColumnCheck integerGrams directData pair0509 134 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair0134
    134 pair_query0134.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair0134
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair0134
      8 9 2 3 0
      0 0 0 0
      pair_query0509.permutations pair_query0134.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair0134
        509 134 8 1 2 10 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query0134
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 3 9
        204 2 10 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0538 ordered_query0210
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 2 9
        196 2 10 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0539 ordered_query0143
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 2 3 8
        196 2 19 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0605 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 3 2 8
        204 2 18 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0606 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0509_0263 :
    rowColumnCheck integerGrams directData pair0509 263 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair0263
    263 pair_query0263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair0263
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair0263
      8 9 4 5 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0509.permutations pair_query0263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair0263
        509 263 8 1 2 1 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query0263
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 5 9
        64 1 20 31 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0540 ordered_query0344
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0831 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 4 9
        72 2 20 24 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0541 ordered_query0277
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 4 5 8
        72 2 21 25 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query0607 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 5 4 8
        64 1 21 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0608 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0870 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0509_0388 :
    rowColumnCheck integerGrams directData pair0509 388 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair0388
    388 pair_query0388.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair0388
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair0388
      8 9 6 7 0
      0 0 0 0
      pair_query0509.permutations pair_query0388.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair0388
        509 388 8 1 2 11 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query0388
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 7 9
        200 2 20 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0542 ordered_query0478
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 6 9
        192 2 20 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0543 ordered_query0411
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 6 7 8
        192 2 23 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0609 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0669 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 7 6 8
        200 2 22 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0610 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0509_0509 :
    rowColumnCheck integerGrams directData pair0509 509 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair0509
    509 pair_query0509.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair0509
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair0509
      8 9 8 9 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0509.permutations pair_query0509.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair0509
        509 509 8 1 2 2 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query0509
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 9 9
        0 0 8 9 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query0612
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0545 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 8 9
        8 1 2 2 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query0545
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 8 9 8
        8 1 12 12 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query0611 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 9 8 8
        0 0 9 8 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0612 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0611 (by decide +kernel))
  · exact scalar057_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0509_0626 :
    rowColumnCheck integerGrams directData pair0509 626 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair0626
    626 pair_query0626.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair0626
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair0626
      8 9 10 11 0
      0 0 0 0
      pair_query0509.permutations pair_query0626.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair0626
        509 626 8 1 2 12 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query0626
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 11 9
        136 1 2 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query0746
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 10 9
        128 1 2 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query0679
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 10 11 8
        128 1 32 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0613 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 11 10 8
        136 1 22 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0614 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0892 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0509_0739 :
    rowColumnCheck integerGrams directData pair0509 739 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair0739
    739 pair_query0739.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair0739
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair0739
      8 9 12 13 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0509.permutations pair_query0739.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair0739
        509 739 8 1 2 3 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query0739
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 13 9
        4 1 20 31 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0548 ordered_query0880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0831 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 12 9
        12 2 20 24 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0549 ordered_query0813
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 12 13 8
        12 2 21 25 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query0615 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 13 12 8
        4 1 21 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0616 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0870 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0509_0848 :
    rowColumnCheck integerGrams directData pair0509 848 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair0848
    848 pair_query0848.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair0848
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair0848
      8 9 14 15 0
      0 0 0 0
      pair_query0509.permutations pair_query0848.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair0848
        509 848 8 1 2 13 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query0848
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 15 9
        140 2 20 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0550 ordered_query1014
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 14 9
        132 2 20 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0551 ordered_query0947
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 14 15 8
        132 2 23 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0617 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0669 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 15 14 8
        140 2 22 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0618 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0509_0953 :
    rowColumnCheck integerGrams directData pair0509 953 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair0953
    953 pair_query0953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair0953
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair0953
      8 9 16 17 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0509.permutations pair_query0953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair0953
        509 953 8 1 2 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query0953
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 17 9
        70 2 1 11 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0552 ordered_query1148
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 17 16 9
        78 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0553 ordered_query1081
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 16 17 8
        78 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0619 ordered_query1147
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 17 16 8
        70 2 2 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0620 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0066 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0509_1054 :
    rowColumnCheck integerGrams directData pair0509 1054 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair1054
    1054 pair_query1054.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair1054
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair1054
      8 9 18 19 0
      0 0 0 0
      pair_query0509.permutations pair_query1054.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair1054
        509 1054 8 1 2 14 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query1054
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 18 19 9
        206 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0554 ordered_query1282
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 19 18 9
        198 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0555 ordered_query1215
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 18 19 8
        198 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0621 ordered_query1281
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 19 18 8
        206 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0622 ordered_query1214
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0509_1289 :
    rowColumnCheck integerGrams directData pair0509 1289 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair1289
    1289 pair_query1289.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair1289
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair1289
      8 9 23 24 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0509.permutations pair_query1289.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair1289
        509 1289 8 1 2 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query1289
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 23 24 9
        102 2 1 11 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0559 ordered_query1617
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 24 23 9
        110 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0560 ordered_query1550
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 23 24 8
        110 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0626 ordered_query1616
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 24 23 8
        102 2 2 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0627 ordered_query1549
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0066 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0509_1376 :
    rowColumnCheck integerGrams directData pair0509 1376 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair1376
    1376 pair_query1376.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair1376
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair1376
      8 9 25 26 0
      0 0 0 0
      pair_query0509.permutations pair_query1376.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair1376
        509 1376 8 1 2 15 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query1376
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 25 26 9
        238 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0561 ordered_query1751
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 26 25 9
        230 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0562 ordered_query1684
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 25 26 8
        230 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0628 ordered_query1750
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 26 25 8
        238 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0629 ordered_query1683
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0509_1576 :
    rowColumnCheck integerGrams directData pair0509 1576 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair1576
    1576 pair_query1576.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair1576
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair1576
      8 9 30 31 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0509.permutations pair_query1576.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair1576
        509 1576 8 1 2 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query1576
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 30 31 9
        100 2 1 11 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0566 ordered_query2086
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 31 30 9
        108 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0567 ordered_query2019
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 30 31 8
        108 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0633 ordered_query2085
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 31 30 8
        100 2 2 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0634 ordered_query2018
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0066 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0509_1649 :
    rowColumnCheck integerGrams directData pair0509 1649 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair1649
    1649 pair_query1649.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair1649
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair1649
      8 9 32 33 0
      0 0 0 0
      pair_query0509.permutations pair_query1649.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair1649
        509 1649 8 1 2 16 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query1649
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 32 33 9
        236 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0568 ordered_query2220
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 33 32 9
        228 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0569 ordered_query2153
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 32 33 8
        228 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0635 ordered_query2219
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 33 32 8
        236 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0636 ordered_query2152
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0509_1814 :
    rowColumnCheck integerGrams directData pair0509 1814 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair1814
    1814 pair_query1814.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair1814
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair1814
      8 9 37 38 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0509.permutations pair_query1814.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair1814
        509 1814 8 1 2 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query1814
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 37 38 9
        69 2 1 11 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0573 ordered_query2555
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 38 37 9
        77 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0574 ordered_query2488
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 37 38 8
        77 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0640 ordered_query2554
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 38 37 8
        69 2 2 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0641 ordered_query2487
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0066 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0509_1873 :
    rowColumnCheck integerGrams directData pair0509 1873 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair1873
    1873 pair_query1873.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair1873
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair1873
      8 9 39 40 0
      0 0 0 0
      pair_query0509.permutations pair_query1873.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair1873
        509 1873 8 1 2 17 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query1873
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 39 40 9
        205 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0575 ordered_query2689
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 40 39 9
        197 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0576 ordered_query2622
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 39 40 8
        197 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0642 ordered_query2688
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 40 39 8
        205 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0643 ordered_query2621
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0509_2069 :
    rowColumnCheck integerGrams directData pair0509 2069 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair2069
    2069 pair_query2069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair2069
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair2069
      8 9 47 48 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0509.permutations pair_query2069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair2069
        509 2069 8 1 2 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query2069
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 47 48 9
        85 2 1 11 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0583 ordered_query3225
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 48 47 9
        93 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0584 ordered_query3158
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 47 48 8
        93 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0650 ordered_query3224
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 48 47 8
        85 2 2 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0651 ordered_query3157
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0066 (by decide +kernel))
  · exact scalar057_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0509_2108 :
    rowColumnCheck integerGrams directData pair0509 2108 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair2108
    2108 pair_query2108.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair2108
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair2108
      8 9 49 50 0
      0 0 0 0
      pair_query0509.permutations pair_query2108.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair2108
        509 2108 8 1 2 18 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query2108
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 49 50 9
        221 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0585 ordered_query3359
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 50 49 9
        213 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0586 ordered_query3292
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 49 50 8
        213 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0652 ordered_query3358
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 50 49 8
        221 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0653 ordered_query3291
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0509_2224 :
    rowColumnCheck integerGrams directData pair0509 2224 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair2224
    2224 pair_query2224.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair2224
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair2224
      8 9 57 58 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0509.permutations pair_query2224.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair2224
        509 2224 8 1 2 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query2224
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 57 58 9
        84 2 1 11 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0593 ordered_query3895
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 58 57 9
        92 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0594 ordered_query3828
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 57 58 8
        92 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0660 ordered_query3894
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 58 57 8
        84 2 2 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0661 ordered_query3827
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0066 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0509_2243 :
    rowColumnCheck integerGrams directData pair0509 2243 = true := by
  apply row_decoded_column integerGrams directData pair0509 pair2243
    2243 pair_query2243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0509 pair2243
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0509 pair2243
      8 9 59 60 0
      0 0 0 0
      pair_query0509.permutations pair_query2243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0509 pair2243
        509 2243 8 1 2 19 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0509 pair_query2243
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 59 60 9
        220 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0595 ordered_query4029
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 60 59 9
        212 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0596 ordered_query3962
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 59 60 8
        212 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0662 ordered_query4028
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 60 59 8
        220 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0663 ordered_query3961
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0510_0002 :
    rowColumnCheck integerGrams directData pair0510 2 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair0002
    2 pair_query0002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair0002
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair0002
      8 10 0 2 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0510.permutations pair_query0002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair0002
        510 2 136 1 2 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query0002
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 2 10
        68 1 10 2 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0536 ordered_query0144
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 0 10
        204 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0538 ordered_query0010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 0 2 8
        204 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0670 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 2 0 8
        68 1 12 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query0672 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0480 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0510_0069 :
    rowColumnCheck integerGrams directData pair0510 69 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair0069
    69 pair_query0069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair0069
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair0069
      8 10 1 3 0
      0 0 0 0
      pair_query0510.permutations pair_query0069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair0069
        510 69 136 1 2 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query0069
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 3 10
        76 2 10 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0537 ordered_query0211
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 1 10
        196 2 10 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0539 ordered_query0077
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 1 3 8
        196 2 18 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0671 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 3 1 8
        76 2 18 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0673 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0505 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0510_0264 :
    rowColumnCheck integerGrams directData pair0510 264 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair0264
    264 pair_query0264.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair0264
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair0264
      8 10 4 6 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0510.permutations pair_query0264.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair0264
        510 264 136 1 2 1 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query0264
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 6 10
        64 1 20 32 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0540 ordered_query0412
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0832 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 4 10
        200 2 20 24 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0542 ordered_query0278
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 4 6 8
        200 2 21 25 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query0674 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 6 4 8
        64 1 22 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0676 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0910 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0510_0327 :
    rowColumnCheck integerGrams directData pair0510 327 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair0327
    327 pair_query0327.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair0327
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair0327
      8 10 5 7 0
      0 0 0 0
      pair_query0510.permutations pair_query0327.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair0327
        510 327 136 1 2 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query0327
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 7 10
        72 2 20 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0541 ordered_query0479
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 5 10
        192 2 20 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0543 ordered_query0345
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 5 7 8
        192 2 22 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0675 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 7 5 8
        72 2 22 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0677 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0510_0510 :
    rowColumnCheck integerGrams directData pair0510 510 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair0510
    510 pair_query0510.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair0510
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair0510
      8 10 8 10 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0510.permutations pair_query0510.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair0510
        510 510 136 1 2 2 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query0510
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 10 10
        0 0 8 10 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query0680
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 8 10
        136 1 2 2 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query0546
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 8 10 8
        136 1 12 12 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query0678 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 10 8 8
        0 0 10 8 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0680 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0678 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0510_0569 :
    rowColumnCheck integerGrams directData pair0510 569 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair0569
    569 pair_query0569.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair0569
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair0569
      8 10 9 11 0
      0 0 0 0
      pair_query0510.permutations pair_query0569.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair0569
        510 569 136 1 2 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query0569
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 11 10
        8 1 2 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query0747
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 9 10
        128 1 2 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query0613
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 9 11 8
        128 1 22 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0679 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0892 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 11 9 8
        8 1 22 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0681 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0892 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0510_0740 :
    rowColumnCheck integerGrams directData pair0510 740 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair0740
    740 pair_query0740.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair0740
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair0740
      8 10 12 14 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0510.permutations pair_query0740.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair0740
        510 740 136 1 2 3 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query0740
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 14 10
        4 1 20 32 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0548 ordered_query0948
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0832 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 12 10
        140 2 20 24 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0550 ordered_query0814
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 12 14 8
        140 2 21 25 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query0682 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 14 12 8
        4 1 22 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0684 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0910 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0510_0795 :
    rowColumnCheck integerGrams directData pair0510 795 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair0795
    795 pair_query0795.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair0795
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair0795
      8 10 13 15 0
      0 0 0 0
      pair_query0510.permutations pair_query0795.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair0795
        510 795 136 1 2 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query0795
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 15 10
        12 2 20 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0549 ordered_query1015
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 13 10
        132 2 20 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0551 ordered_query0881
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 13 15 8
        132 2 22 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0683 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 15 13 8
        12 2 22 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0685 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0641 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0510_0954 :
    rowColumnCheck integerGrams directData pair0510 954 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair0954
    954 pair_query0954.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair0954
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair0954
      8 10 16 18 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0510.permutations pair_query0954.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair0954
        510 954 136 1 2 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query0954
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 18 10
        70 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0552 ordered_query1216
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 18 16 10
        206 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0554 ordered_query1082
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 16 18 8
        206 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0686 ordered_query1214
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 18 16 8
        70 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0688 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0510_1005 :
    rowColumnCheck integerGrams directData pair0510 1005 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair1005
    1005 pair_query1005.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair1005
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair1005
      8 10 17 19 0
      0 0 0 0
      pair_query0510.permutations pair_query1005.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair1005
        510 1005 136 1 2 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query1005
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 17 19 10
        78 3 1 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0553 ordered_query1283
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 19 17 10
        198 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0555 ordered_query1149
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 17 19 8
        198 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0687 ordered_query1281
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 19 17 8
        78 3 3 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0689 ordered_query1147
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0510_1290 :
    rowColumnCheck integerGrams directData pair0510 1290 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair1290
    1290 pair_query1290.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair1290
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair1290
      8 10 23 25 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0510.permutations pair_query1290.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair1290
        510 1290 136 1 2 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query1290
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 23 25 10
        102 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0559 ordered_query1685
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 25 23 10
        238 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0561 ordered_query1551
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 23 25 8
        238 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0693 ordered_query1683
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 25 23 8
        102 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0695 ordered_query1549
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0510_1334 :
    rowColumnCheck integerGrams directData pair0510 1334 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair1334
    1334 pair_query1334.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair1334
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair1334
      8 10 24 26 0
      0 0 0 0
      pair_query0510.permutations pair_query1334.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair1334
        510 1334 136 1 2 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query1334
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 24 26 10
        110 3 1 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0560 ordered_query1752
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 26 24 10
        230 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0562 ordered_query1618
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 24 26 8
        230 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0694 ordered_query1750
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 26 24 8
        110 3 3 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0696 ordered_query1616
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0510_1577 :
    rowColumnCheck integerGrams directData pair0510 1577 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair1577
    1577 pair_query1577.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair1577
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair1577
      8 10 30 32 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0510.permutations pair_query1577.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair1577
        510 1577 136 1 2 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query1577
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 30 32 10
        100 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0566 ordered_query2154
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 32 30 10
        236 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0568 ordered_query2020
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 30 32 8
        236 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0700 ordered_query2152
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 32 30 8
        100 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0702 ordered_query2018
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0510_1614 :
    rowColumnCheck integerGrams directData pair0510 1614 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair1614
    1614 pair_query1614.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair1614
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair1614
      8 10 31 33 0
      0 0 0 0
      pair_query0510.permutations pair_query1614.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair1614
        510 1614 136 1 2 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query1614
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 31 33 10
        108 3 1 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0567 ordered_query2221
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 33 31 10
        228 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0569 ordered_query2087
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 31 33 8
        228 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0701 ordered_query2219
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 33 31 8
        108 3 3 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0703 ordered_query2085
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0510_1815 :
    rowColumnCheck integerGrams directData pair0510 1815 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair1815
    1815 pair_query1815.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair1815
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair1815
      8 10 37 39 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0510.permutations pair_query1815.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair1815
        510 1815 136 1 2 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query1815
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 37 39 10
        69 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0573 ordered_query2623
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 39 37 10
        205 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0575 ordered_query2489
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 37 39 8
        205 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0707 ordered_query2621
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 39 37 8
        69 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0709 ordered_query2487
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0510_1845 :
    rowColumnCheck integerGrams directData pair0510 1845 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair1845
    1845 pair_query1845.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair1845
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair1845
      8 10 38 40 0
      0 0 0 0
      pair_query0510.permutations pair_query1845.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair1845
        510 1845 136 1 2 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query1845
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 38 40 10
        77 3 1 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0574 ordered_query2690
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 40 38 10
        197 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0576 ordered_query2556
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 38 40 8
        197 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0708 ordered_query2688
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 40 38 8
        77 3 3 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0710 ordered_query2554
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0510_2070 :
    rowColumnCheck integerGrams directData pair0510 2070 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair2070
    2070 pair_query2070.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair2070
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair2070
      8 10 47 49 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0510.permutations pair_query2070.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair2070
        510 2070 136 1 2 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query2070
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 47 49 10
        85 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0583 ordered_query3293
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 49 47 10
        221 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0585 ordered_query3159
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 47 49 8
        221 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0717 ordered_query3291
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 49 47 8
        85 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0719 ordered_query3157
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0510_2090 :
    rowColumnCheck integerGrams directData pair0510 2090 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair2090
    2090 pair_query2090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair2090
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair2090
      8 10 48 50 0
      0 0 0 0
      pair_query0510.permutations pair_query2090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair2090
        510 2090 136 1 2 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query2090
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 48 50 10
        93 3 1 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0584 ordered_query3360
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 50 48 10
        213 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0586 ordered_query3226
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 48 50 8
        213 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0718 ordered_query3358
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 50 48 8
        93 3 3 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0720 ordered_query3224
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0510_2225 :
    rowColumnCheck integerGrams directData pair0510 2225 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair2225
    2225 pair_query2225.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair2225
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair2225
      8 10 57 59 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0510.permutations pair_query2225.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair2225
        510 2225 136 1 2 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query2225
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 57 59 10
        84 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0593 ordered_query3963
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 59 57 10
        220 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0595 ordered_query3829
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 57 59 8
        220 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0727 ordered_query3961
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 59 57 8
        84 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0729 ordered_query3827
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0510_2235 :
    rowColumnCheck integerGrams directData pair0510 2235 = true := by
  apply row_decoded_column integerGrams directData pair0510 pair2235
    2235 pair_query2235.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0510 pair2235
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0510 pair2235
      8 10 58 60 0
      0 0 0 0
      pair_query0510.permutations pair_query2235.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0510 pair2235
        510 2235 136 1 2 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0510 pair_query2235
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 58 60 10
        92 3 1 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0594 ordered_query4030
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 60 58 10
        212 3 1 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0596 ordered_query3896
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 58 60 8
        212 3 3 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0728 ordered_query4028
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 60 58 8
        92 3 3 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0730 ordered_query3894
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0062 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0511_0003 :
    rowColumnCheck integerGrams directData pair0511 3 = true := by
  apply row_decoded_column integerGrams directData pair0511 pair0003
    3 pair_query0003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair0003
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0511 pair0003
      8 11 0 3 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0511.permutations pair_query0003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0511 pair0003
        511 3 128 1 2 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0511 pair_query0003
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 3 11
        68 1 10 3 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0536 ordered_query0212
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0403 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 0 11
        196 2 10 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0539 ordered_query0011
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 0 3 8
        196 2 17 1 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0737 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 3 0 8
        68 1 13 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query0740 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0520 (by decide +kernel))
  · exact scalar057_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0511_0068 :
    rowColumnCheck integerGrams directData pair0511 68 = true := by
  apply row_decoded_column integerGrams directData pair0511 pair0068
    68 pair_query0068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair0068
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0511 pair0068
      8 11 1 2 0
      0 0 0 0
      pair_query0511.permutations pair_query0068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0511 pair0068
        511 68 128 1 2 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0511 pair_query0068
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 2 11
        76 2 10 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0537 ordered_query0145
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 1 11
        204 2 10 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0538 ordered_query0078
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 1 2 8
        204 2 19 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0738 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0533 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 2 1 8
        76 2 19 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0739 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0533 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0511_0265 :
    rowColumnCheck integerGrams directData pair0511 265 = true := by
  apply row_decoded_column integerGrams directData pair0511 pair0265
    265 pair_query0265.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair0265
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0511 pair0265
      8 11 4 7 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0511.permutations pair_query0265.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0511 pair0265
        511 265 128 1 2 1 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0511 pair_query0265
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 7 11
        64 1 20 33 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0540 ordered_query0480
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0833 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 4 11
        192 2 20 24 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0543 ordered_query0279
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 4 7 8
        192 2 21 25 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query0741 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 7 4 8
        64 1 23 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0744 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0950 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0511_0326 :
    rowColumnCheck integerGrams directData pair0511 326 = true := by
  apply row_decoded_column integerGrams directData pair0511 pair0326
    326 pair_query0326.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair0326
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0511 pair0326
      8 11 5 6 0
      0 0 0 0
      pair_query0511.permutations pair_query0326.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0511 pair0326
        511 326 128 1 2 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0511 pair_query0326
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 6 11
        72 2 20 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0541 ordered_query0413
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 5 11
        200 2 20 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0542 ordered_query0346
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 5 6 8
        200 2 23 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0742 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0669 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 6 5 8
        72 2 23 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0743 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0669 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0511_0511 :
    rowColumnCheck integerGrams directData pair0511 511 = true := by
  apply row_decoded_column integerGrams directData pair0511 pair0511
    511 pair_query0511.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair0511
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0511 pair0511
      8 11 8 11 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0511.permutations pair_query0511.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0511 pair0511
        511 511 128 1 2 2 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0511 pair_query0511
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 11 11
        0 0 8 11 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query0748
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0547 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 8 11
        128 1 2 2 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query0547
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 8 11 8
        128 1 12 12 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query0745 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 11 8 8
        0 0 11 8 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0748 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0745 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0511_0568 :
    rowColumnCheck integerGrams directData pair0511 568 = true := by
  apply row_decoded_column integerGrams directData pair0511 pair0568
    568 pair_query0568.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair0568
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0511 pair0568
      8 11 9 10 0
      0 0 0 0
      pair_query0511.permutations pair_query0568.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0511 pair0568
        511 568 128 1 2 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0511 pair_query0568
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 10 11
        8 1 2 22 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query0681
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 9 11
        136 1 2 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query0614
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 9 10 8
        136 1 32 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0746 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 10 9 8
        8 1 32 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0747 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1292 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0511_0741 :
    rowColumnCheck integerGrams directData pair0511 741 = true := by
  apply row_decoded_column integerGrams directData pair0511 pair0741
    741 pair_query0741.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair0741
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0511 pair0741
      8 11 12 15 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0511.permutations pair_query0741.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0511 pair0741
        511 741 128 1 2 3 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0511 pair_query0741
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 15 11
        4 1 20 33 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0548 ordered_query1016
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0833 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 12 11
        132 2 20 24 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0551 ordered_query0815
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 12 15 8
        132 2 21 25 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query0749 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0613 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 15 12 8
        4 1 23 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0752 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0950 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0511_0794 :
    rowColumnCheck integerGrams directData pair0511 794 = true := by
  apply row_decoded_column integerGrams directData pair0511 pair0794
    794 pair_query0794.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair0794
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0511 pair0794
      8 11 13 14 0
      0 0 0 0
      pair_query0511.permutations pair_query0794.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0511 pair0794
        511 794 128 1 2 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0511 pair_query0794
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 14 11
        12 2 20 26 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0549 ordered_query0949
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 13 11
        140 2 20 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0550 ordered_query0882
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 13 14 8
        140 2 23 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0750 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0669 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 14 13 8
        12 2 23 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0751 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0669 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0511_0955 :
    rowColumnCheck integerGrams directData pair0511 955 = true := by
  apply row_decoded_column integerGrams directData pair0511 pair0955
    955 pair_query0955.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair0955
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0511 pair0955
      8 11 16 19 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0511.permutations pair_query0955.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0511 pair0955
        511 955 128 1 2 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0511 pair_query0955
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 19 11
        70 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0552 ordered_query1284
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 19 16 11
        198 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0555 ordered_query1083
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 16 19 8
        198 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0753 ordered_query1281
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 19 16 8
        70 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0756 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0511_1004 :
    rowColumnCheck integerGrams directData pair0511 1004 = true := by
  apply row_decoded_column integerGrams directData pair0511 pair1004
    1004 pair_query1004.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair1004
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0511 pair1004
      8 11 17 18 0
      0 0 0 0
      pair_query0511.permutations pair_query1004.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0511 pair1004
        511 1004 128 1 2 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0511 pair_query1004
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 17 18 11
        78 3 1 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0553 ordered_query1217
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 18 17 11
        206 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0554 ordered_query1150
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 17 18 8
        206 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0754 ordered_query1214
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 18 17 8
        78 3 4 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0755 ordered_query1147
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0511_1291 :
    rowColumnCheck integerGrams directData pair0511 1291 = true := by
  apply row_decoded_column integerGrams directData pair0511 pair1291
    1291 pair_query1291.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair1291
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0511 pair1291
      8 11 23 26 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0511.permutations pair_query1291.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0511 pair1291
        511 1291 128 1 2 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0511 pair_query1291
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 23 26 11
        102 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0559 ordered_query1753
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 26 23 11
        230 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0562 ordered_query1552
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 23 26 8
        230 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0760 ordered_query1750
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 26 23 8
        102 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0763 ordered_query1549
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0511_1333 :
    rowColumnCheck integerGrams directData pair0511 1333 = true := by
  apply row_decoded_column integerGrams directData pair0511 pair1333
    1333 pair_query1333.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair1333
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0511 pair1333
      8 11 24 25 0
      0 0 0 0
      pair_query0511.permutations pair_query1333.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0511 pair1333
        511 1333 128 1 2 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0511 pair_query1333
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 24 25 11
        110 3 1 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0560 ordered_query1686
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 25 24 11
        238 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0561 ordered_query1619
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 24 25 8
        238 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0761 ordered_query1683
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 25 24 8
        110 3 4 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0762 ordered_query1616
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0511_1578 :
    rowColumnCheck integerGrams directData pair0511 1578 = true := by
  apply row_decoded_column integerGrams directData pair0511 pair1578
    1578 pair_query1578.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair1578
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0511 pair1578
      8 11 30 33 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0511.permutations pair_query1578.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0511 pair1578
        511 1578 128 1 2 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0511 pair_query1578
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 30 33 11
        100 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0566 ordered_query2222
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 33 30 11
        228 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0569 ordered_query2021
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 30 33 8
        228 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0767 ordered_query2219
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 33 30 8
        100 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0770 ordered_query2018
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0511_1613 :
    rowColumnCheck integerGrams directData pair0511 1613 = true := by
  apply row_decoded_column integerGrams directData pair0511 pair1613
    1613 pair_query1613.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair1613
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0511 pair1613
      8 11 31 32 0
      0 0 0 0
      pair_query0511.permutations pair_query1613.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0511 pair1613
        511 1613 128 1 2 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0511 pair_query1613
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 31 32 11
        108 3 1 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0567 ordered_query2155
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 32 31 11
        236 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0568 ordered_query2088
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 31 32 8
        236 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0768 ordered_query2152
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 32 31 8
        108 3 4 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0769 ordered_query2085
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0511_1816 :
    rowColumnCheck integerGrams directData pair0511 1816 = true := by
  apply row_decoded_column integerGrams directData pair0511 pair1816
    1816 pair_query1816.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair1816
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0511 pair1816
      8 11 37 40 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0511.permutations pair_query1816.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0511 pair1816
        511 1816 128 1 2 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0511 pair_query1816
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 37 40 11
        69 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0573 ordered_query2691
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 40 37 11
        197 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0576 ordered_query2490
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 37 40 8
        197 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0774 ordered_query2688
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 40 37 8
        69 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0777 ordered_query2487
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0511_1844 :
    rowColumnCheck integerGrams directData pair0511 1844 = true := by
  apply row_decoded_column integerGrams directData pair0511 pair1844
    1844 pair_query1844.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair1844
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0511 pair1844
      8 11 38 39 0
      0 0 0 0
      pair_query0511.permutations pair_query1844.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0511 pair1844
        511 1844 128 1 2 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0511 pair_query1844
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 38 39 11
        77 3 1 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0574 ordered_query2624
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 39 38 11
        205 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0575 ordered_query2557
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 38 39 8
        205 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0775 ordered_query2621
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 39 38 8
        77 3 4 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0776 ordered_query2554
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0511_2071 :
    rowColumnCheck integerGrams directData pair0511 2071 = true := by
  apply row_decoded_column integerGrams directData pair0511 pair2071
    2071 pair_query2071.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair2071
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0511 pair2071
      8 11 47 50 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0511.permutations pair_query2071.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0511 pair2071
        511 2071 128 1 2 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0511 pair_query2071
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 47 50 11
        85 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0583 ordered_query3361
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 50 47 11
        213 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0586 ordered_query3160
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 47 50 8
        213 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0784 ordered_query3358
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 50 47 8
        85 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0787 ordered_query3157
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0511_2089 :
    rowColumnCheck integerGrams directData pair0511 2089 = true := by
  apply row_decoded_column integerGrams directData pair0511 pair2089
    2089 pair_query2089.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair2089
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0511 pair2089
      8 11 48 49 0
      0 0 0 0
      pair_query0511.permutations pair_query2089.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0511 pair2089
        511 2089 128 1 2 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0511 pair_query2089
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 48 49 11
        93 3 1 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0584 ordered_query3294
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 49 48 11
        221 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0585 ordered_query3227
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 48 49 8
        221 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0785 ordered_query3291
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 49 48 8
        93 3 4 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0786 ordered_query3224
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0511_2226 :
    rowColumnCheck integerGrams directData pair0511 2226 = true := by
  apply row_decoded_column integerGrams directData pair0511 pair2226
    2226 pair_query2226.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair2226
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0511 pair2226
      8 11 57 60 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0511.permutations pair_query2226.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0511 pair2226
        511 2226 128 1 2 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0511 pair_query2226
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 57 60 11
        84 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0593 ordered_query4031
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 60 57 11
        212 3 1 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0596 ordered_query3830
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 57 60 8
        212 3 2 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query0794 ordered_query4028
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 60 57 8
        84 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0797 ordered_query3827
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0511_2234 :
    rowColumnCheck integerGrams directData pair0511 2234 = true := by
  apply row_decoded_column integerGrams directData pair0511 pair2234
    2234 pair_query2234.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0511 pair2234
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0511 pair2234
      8 11 58 59 0
      0 0 0 0
      pair_query0511.permutations pair_query2234.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0511 pair2234
        511 2234 128 1 2 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0511 pair_query2234
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 58 59 11
        92 3 1 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0594 ordered_query3964
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 59 58 11
        220 3 1 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0595 ordered_query3897
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 58 59 8
        220 3 4 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0795 ordered_query3961
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 59 58 8
        92 3 4 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0796 ordered_query3894
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0080 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0512_0004 :
    rowColumnCheck integerGrams directData pair0512 4 = true := by
  apply row_decoded_column integerGrams directData pair0512 pair0004
    4 pair_query0004.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair0004
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0512 pair0004
      8 12 0 4 0
      0 0 0 0
      pair_query0512.permutations pair_query0004.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0512 pair0004
        512 4 4 1 10 0 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0512 pair_query0004
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 4 12
        68 1 10 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0536 ordered_query0280
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0420 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 0 12
        64 1 20 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0540 ordered_query0012
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0800 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 0 4 8
        64 1 10 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0804 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 4 0 8
        68 1 30 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0808 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1200 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0512_0071 :
    rowColumnCheck integerGrams directData pair0512 71 = true := by
  apply row_decoded_column integerGrams directData pair0512 pair0071
    71 pair_query0071.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair0071
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0512 pair0071
      8 12 1 5 0
      0 0 0 0
      pair_query0512.permutations pair_query0071.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0512 pair0071
        512 71 4 1 10 1 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0512 pair_query0071
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 5 12
        76 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0537 ordered_query0347
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 1 12
        72 2 20 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0541 ordered_query0079
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 1 5 8
        72 2 10 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0805 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 5 1 8
        76 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0809 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0512_0137 :
    rowColumnCheck integerGrams directData pair0512 137 = true := by
  apply row_decoded_column integerGrams directData pair0512 pair0137
    137 pair_query0137.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair0137
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0512 pair0137
      8 12 2 6 0
      0 0 0 0
      pair_query0512.permutations pair_query0137.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0512 pair0137
        512 137 4 1 10 2 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0512 pair_query0137
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 6 12
        204 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0538 ordered_query0414
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 2 12
        200 2 20 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0542 ordered_query0146
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 2 6 8
        200 2 10 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0806 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 6 2 8
        204 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0810 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0512_0202 :
    rowColumnCheck integerGrams directData pair0512 202 = true := by
  apply row_decoded_column integerGrams directData pair0512 pair0202
    202 pair_query0202.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair0202
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0512 pair0202
      8 12 3 7 0
      0 0 0 0
      pair_query0512.permutations pair_query0202.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0512 pair0202
        512 202 4 1 10 3 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0512 pair_query0202
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 7 12
        196 2 10 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0539 ordered_query0481
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 3 12
        192 2 20 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0543 ordered_query0213
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 3 7 8
        192 2 10 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0807 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 7 3 8
        196 2 24 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0811 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0673 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0512_0512 :
    rowColumnCheck integerGrams directData pair0512 512 = true := by
  apply row_decoded_column integerGrams directData pair0512 pair0512
    512 pair_query0512.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair0512
    23865452385123749400000000000 16 4
    (34602567905933968974342489180 + (38385303990768259414284475080 + (87506126367007252498544280330 + (87506126367007252498544280330 + 38385303990768259414284475080))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0512 pair0512
      8 12 8 12 34602567905933968974342489180
      38385303990768259414284475080 87506126367007252498544280330 87506126367007252498544280330 38385303990768259414284475080
      pair_query0512.permutations pair_query0512.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0512 pair0512
        512 512 4 1 10 10 20
        1 1 34602567905933968974342489180 34602567905933968974342489180
        _ _ IntegerQuarticData.holo1 pair_query0512 pair_query0512
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 12 12
        0 0 8 12 67
        1 1 38385303990768259414284475080 38385303990768259414284475080 IntegerQuarticData.mixed0
        ordered_query0544 ordered_query0816
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0548 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 8 12
        4 1 20 20 40
        1 1 87506126367007252498544280330 87506126367007252498544280330 IntegerQuarticData.mixed1
        ordered_query0548 ordered_query0548
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0820 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 8 12 8
        4 1 30 30 40
        1 1 87506126367007252498544280330 87506126367007252498544280330 IntegerQuarticData.mixed1
        ordered_query0812 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 12 8 8
        0 0 12 8 67
        1 1 38385303990768259414284475080 38385303990768259414284475080 IntegerQuarticData.mixed0
        ordered_query0816 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0812 (by decide +kernel))
  · exact scalar047_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0512_0571 :
    rowColumnCheck integerGrams directData pair0512 571 = true := by
  apply row_decoded_column integerGrams directData pair0512 pair0571
    571 pair_query0571.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair0571
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0512 pair0571
      8 12 9 13 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0512.permutations pair_query0571.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0512 pair0571
        512 571 4 1 10 11 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0512 pair_query0571
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 13 12
        8 1 2 13 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0545 ordered_query0883
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 9 12
        12 2 20 21 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0549 ordered_query0615
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 9 13 8
        12 2 24 25 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0813 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 13 9 8
        8 1 3 12 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0817 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0132 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0512_0629 :
    rowColumnCheck integerGrams directData pair0512 629 = true := by
  apply row_decoded_column integerGrams directData pair0512 pair0629
    629 pair_query0629.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair0629
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0512 pair0629
      8 12 10 14 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0512.permutations pair_query0629.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0512 pair0629
        512 629 4 1 10 12 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0512 pair_query0629
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 14 12
        136 1 2 13 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0546 ordered_query0950
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 10 12
        140 2 20 21 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0550 ordered_query0682
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 10 14 8
        140 2 24 25 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0814 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 14 10 8
        136 1 3 12 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0818 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0132 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0512_0686 :
    rowColumnCheck integerGrams directData pair0512 686 = true := by
  apply row_decoded_column integerGrams directData pair0512 pair0686
    686 pair_query0686.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair0686
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0512 pair0686
      8 12 11 15 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0512.permutations pair_query0686.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0512 pair0686
        512 686 4 1 10 13 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0512 pair_query0686
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 15 12
        128 1 2 13 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0547 ordered_query1017
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 11 12
        132 2 20 21 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0551 ordered_query0749
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0581 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 11 15 8
        132 2 24 25 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0815 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0697 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 15 11 8
        128 1 3 12 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0819 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0132 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0512_0956 :
    rowColumnCheck integerGrams directData pair0512 956 = true := by
  apply row_decoded_column integerGrams directData pair0512 pair0956
    956 pair_query0956.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair0956
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0512 pair0956
      8 12 16 20 0
      0 0 0 0
      pair_query0512.permutations pair_query0956.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0512 pair0956
        512 956 4 1 10 4 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0512 pair_query0956
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 20 12
        70 2 1 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0552 ordered_query1352
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 16 12
        66 2 8 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query1084
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 16 20 8
        66 2 1 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0820 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 20 16 8
        70 2 9 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0824 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0262 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0512_1198 :
    rowColumnCheck integerGrams directData pair0512 1198 = true := by
  apply row_decoded_column integerGrams directData pair0512 pair1198
    1198 pair_query1198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair1198
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0512 pair1198
      8 12 21 22 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0512.permutations pair_query1198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0512 pair1198
        512 1198 4 1 10 14 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0512 pair_query1198
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 22 12
        2 1 5 16 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0557 ordered_query1486
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 21 12
        6 2 8 18 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0558 ordered_query1419
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 21 22 8
        6 2 9 19 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0825 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 22 21 8
        2 1 6 15 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0826 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0255 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0512_1292 :
    rowColumnCheck integerGrams directData pair0512 1292 = true := by
  apply row_decoded_column integerGrams directData pair0512 pair1292
    1292 pair_query1292.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair1292
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0512 pair1292
      8 12 23 27 0
      0 0 0 0
      pair_query0512.permutations pair_query1292.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0512 pair1292
        512 1292 4 1 10 5 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0512 pair_query1292
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 23 27 12
        102 2 1 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0559 ordered_query1821
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 23 12
        98 2 8 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query1553
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 23 27 8
        98 2 1 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0827 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 27 23 8
        102 2 9 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0831 ordered_query1549
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0262 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0512_1499 :
    rowColumnCheck integerGrams directData pair0512 1499 = true := by
  apply row_decoded_column integerGrams directData pair0512 pair1499
    1499 pair_query1499.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair1499
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0512 pair1499
      8 12 28 29 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0512.permutations pair_query1499.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0512 pair1499
        512 1499 4 1 10 15 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0512 pair_query1499
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 29 12
        34 1 5 16 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0564 ordered_query1955
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 29 28 12
        38 2 8 18 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0565 ordered_query1888
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 28 29 8
        38 2 9 19 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0832 ordered_query1951
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 29 28 8
        34 1 6 15 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0833 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0255 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0512_1579 :
    rowColumnCheck integerGrams directData pair0512 1579 = true := by
  apply row_decoded_column integerGrams directData pair0512 pair1579
    1579 pair_query1579.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair1579
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0512 pair1579
      8 12 30 34 0
      0 0 0 0
      pair_query0512.permutations pair_query1579.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0512 pair1579
        512 1579 4 1 10 6 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0512 pair_query1579
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 30 34 12
        100 2 1 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0566 ordered_query2290
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 30 12
        96 2 8 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query2022
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 30 34 8
        96 2 1 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0834 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 34 30 8
        100 2 9 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0838 ordered_query2018
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0262 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0512_1751 :
    rowColumnCheck integerGrams directData pair0512 1751 = true := by
  apply row_decoded_column integerGrams directData pair0512 pair1751
    1751 pair_query1751.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair1751
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0512 pair1751
      8 12 35 36 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0512.permutations pair_query1751.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0512 pair1751
        512 1751 4 1 10 16 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0512 pair_query1751
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 36 12
        32 1 5 16 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0571 ordered_query2424
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 36 35 12
        36 2 8 18 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0572 ordered_query2357
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 35 36 8
        36 2 9 19 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0839 ordered_query2420
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 36 35 8
        32 1 6 15 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0840 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0255 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0512_1817 :
    rowColumnCheck integerGrams directData pair0512 1817 = true := by
  apply row_decoded_column integerGrams directData pair0512 pair1817
    1817 pair_query1817.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair1817
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0512 pair1817
      8 12 37 41 0
      0 0 0 0
      pair_query0512.permutations pair_query1817.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0512 pair1817
        512 1817 4 1 10 7 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0512 pair_query1817
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 37 41 12
        69 2 1 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0573 ordered_query2759
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 41 37 12
        65 2 8 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0577 ordered_query2491
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 37 41 8
        65 2 1 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0841 ordered_query2755
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 41 37 8
        69 2 9 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0845 ordered_query2487
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0262 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0512_1954 :
    rowColumnCheck integerGrams directData pair0512 1954 = true := by
  apply row_decoded_column integerGrams directData pair0512 pair1954
    1954 pair_query1954.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair1954
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0512 pair1954
      8 12 42 43 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0512.permutations pair_query1954.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0512 pair1954
        512 1954 4 1 10 17 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0512 pair_query1954
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 42 43 12
        1 1 5 16 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0578 ordered_query2893
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 43 42 12
        5 2 8 18 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0579 ordered_query2826
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 42 43 8
        5 2 9 19 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0846 ordered_query2889
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 43 42 8
        1 1 6 15 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0847 ordered_query2822
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0255 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0512_2072 :
    rowColumnCheck integerGrams directData pair0512 2072 = true := by
  apply row_decoded_column integerGrams directData pair0512 pair2072
    2072 pair_query2072.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair2072
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0512 pair2072
      8 12 47 51 0
      0 0 0 0
      pair_query0512.permutations pair_query2072.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0512 pair2072
        512 2072 4 1 10 8 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0512 pair_query2072
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 47 51 12
        85 2 1 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0583 ordered_query3429
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 51 47 12
        81 2 8 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0587 ordered_query3161
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 47 51 8
        81 2 1 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0851 ordered_query3425
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 51 47 8
        85 2 9 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0855 ordered_query3157
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0262 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0512_2159 :
    rowColumnCheck integerGrams directData pair0512 2159 = true := by
  apply row_decoded_column integerGrams directData pair0512 pair2159
    2159 pair_query2159.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair2159
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0512 pair2159
      8 12 52 53 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0512.permutations pair_query2159.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0512 pair2159
        512 2159 4 1 10 18 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0512 pair_query2159
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 53 12
        17 1 5 16 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0588 ordered_query3563
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 53 52 12
        21 2 8 18 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0589 ordered_query3496
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 52 53 8
        21 2 9 19 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0856 ordered_query3559
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 53 52 8
        17 1 6 15 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0857 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0255 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0512_2227 :
    rowColumnCheck integerGrams directData pair0512 2227 = true := by
  apply row_decoded_column integerGrams directData pair0512 pair2227
    2227 pair_query2227.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair2227
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0512 pair2227
      8 12 57 61 0
      0 0 0 0
      pair_query0512.permutations pair_query2227.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0512 pair2227
        512 2227 4 1 10 9 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0512 pair_query2227
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 57 61 12
        84 2 1 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0593 ordered_query4099
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 57 12
        80 2 8 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0597 ordered_query3831
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 57 61 8
        80 2 1 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0861 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 61 57 8
        84 2 9 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0865 ordered_query3827
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0262 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0512_2264 :
    rowColumnCheck integerGrams directData pair0512 2264 = true := by
  apply row_decoded_column integerGrams directData pair0512 pair2264
    2264 pair_query2264.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0512 pair2264
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0512 pair2264
      8 12 62 63 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0512.permutations pair_query2264.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0512 pair2264
        512 2264 4 1 10 19 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0512 pair_query2264
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0219 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 63 12
        16 1 5 16 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0598 ordered_query4233
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 62 12
        20 2 8 18 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0599 ordered_query4166
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 62 63 8
        20 2 9 19 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0866 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 63 62 8
        16 1 6 15 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0867 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0255 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0513_0005 :
    rowColumnCheck integerGrams directData pair0513 5 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair0005
    5 pair_query0005.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair0005
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair0005
      8 13 0 5 0
      0 0 0 0
      pair_query0513.permutations pair_query0005.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair0005
        513 5 12 2 10 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query0005
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 5 13
        68 1 10 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0536 ordered_query0348
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0421 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 0 13
        72 2 20 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0541 ordered_query0013
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 0 5 8
        72 2 17 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0871 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 5 0 8
        68 1 31 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0876 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1240 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0513_0070 :
    rowColumnCheck integerGrams directData pair0513 70 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair0070
    70 pair_query0070.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair0070
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair0070
      8 13 1 4 0
      0 0 0 0
      pair_query0513.permutations pair_query0070.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair0070
        513 70 12 2 10 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query0070
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 4 13
        76 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0537 ordered_query0281
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 1 13
        64 1 20 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0540 ordered_query0080
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0801 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 1 4 8
        64 1 11 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0872 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0470 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 4 1 8
        76 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0875 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0513_0138 :
    rowColumnCheck integerGrams directData pair0513 138 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair0138
    138 pair_query0138.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair0138
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair0138
      8 13 2 7 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0513.permutations pair_query0138.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair0138
        513 138 12 2 10 8 14
        1 1 (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query0138
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 7 13
        204 2 10 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0538 ordered_query0482
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 2 13
        192 2 20 8 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0543 ordered_query0147
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 2 7 8
        192 2 19 25 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query0873 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 7 2 8
        204 2 26 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0878 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0513_0201 :
    rowColumnCheck integerGrams directData pair0513 201 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair0201
    201 pair_query0201.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair0201
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair0201
      8 13 3 6 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0513.permutations pair_query0201.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair0201
        513 201 12 2 10 9 14
        1 1 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query0201
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 6 13
        196 2 10 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0539 ordered_query0415
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 3 13
        200 2 20 9 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0542 ordered_query0214
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 3 6 8
        200 2 18 25 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query0874 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 6 3 8
        196 2 27 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0877 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0513_0513 :
    rowColumnCheck integerGrams directData pair0513 513 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair0513
    513 pair_query0513.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair0513
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair0513
      8 13 8 13 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0513.permutations pair_query0513.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair0513
        513 513 12 2 10 10 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query0513
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 13 13
        0 0 8 13 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query0884
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0549 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 8 13
        12 2 20 20 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0549 ordered_query0549
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 8 13 8
        12 2 25 25 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query0879 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 13 8 8
        0 0 13 8 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0884 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0879 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0513_0570 :
    rowColumnCheck integerGrams directData pair0513 570 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair0570
    570 pair_query0570.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair0570
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair0570
      8 13 9 12 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query0513.permutations pair_query0570.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair0570
        513 570 12 2 10 11 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query0570
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 12 13
        8 1 2 3 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query0817
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 9 13
        4 1 20 21 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0548 ordered_query0616
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0821 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 9 12 8
        4 1 31 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0880 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 12 9 8
        8 1 13 12 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query0883 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0532 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_0513_0630 :
    rowColumnCheck integerGrams directData pair0513 630 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair0630
    630 pair_query0630.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair0630
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair0630
      8 13 10 15 0
      0 0 0 0
      pair_query0513.permutations pair_query0630.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair0630
        513 630 12 2 10 12 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query0630
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 15 13
        136 1 2 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query1018
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 10 13
        132 2 20 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0551 ordered_query0683
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 10 15 8
        132 2 27 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0881 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 15 10 8
        136 1 23 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0886 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0932 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0513_0685 :
    rowColumnCheck integerGrams directData pair0513 685 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair0685
    685 pair_query0685.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair0685
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair0685
      8 13 11 14 0
      0 0 0 0
      pair_query0513.permutations pair_query0685.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair0685
        513 685 12 2 10 13 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query0685
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 14 13
        128 1 2 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query0951
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 11 13
        140 2 20 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0550 ordered_query0750
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 11 14 8
        140 2 26 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0882 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 14 11 8
        128 1 33 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0885 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1332 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0513_1006 :
    rowColumnCheck integerGrams directData pair0513 1006 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair1006
    1006 pair_query1006.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair1006
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair1006
      8 13 17 20 0
      0 0 0 0
      pair_query0513.permutations pair_query1006.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair1006
        513 1006 12 2 10 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query1006
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 17 20 13
        78 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0553 ordered_query1353
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 17 13
        66 2 8 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query1152
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 17 20 8
        66 2 2 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0888 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 20 17 8
        78 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0891 ordered_query1147
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0513_1335 :
    rowColumnCheck integerGrams directData pair0513 1335 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair1335
    1335 pair_query1335.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair1335
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair1335
      8 13 24 27 0
      0 0 0 0
      pair_query0513.permutations pair_query1335.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair1335
        513 1335 12 2 10 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query1335
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 24 27 13
        110 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0560 ordered_query1822
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 24 13
        98 2 8 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query1621
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 24 27 8
        98 2 2 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0895 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 27 24 8
        110 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0898 ordered_query1616
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0513_1615 :
    rowColumnCheck integerGrams directData pair0513 1615 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair1615
    1615 pair_query1615.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair1615
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair1615
      8 13 31 34 0
      0 0 0 0
      pair_query0513.permutations pair_query1615.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair1615
        513 1615 12 2 10 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query1615
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 31 34 13
        108 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0567 ordered_query2291
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 31 13
        96 2 8 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query2090
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 31 34 8
        96 2 2 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0902 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 34 31 8
        108 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0905 ordered_query2085
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0513_1846 :
    rowColumnCheck integerGrams directData pair0513 1846 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair1846
    1846 pair_query1846.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair1846
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair1846
      8 13 38 41 0
      0 0 0 0
      pair_query0513.permutations pair_query1846.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair1846
        513 1846 12 2 10 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query1846
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 38 41 13
        77 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0574 ordered_query2760
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 41 38 13
        65 2 8 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0577 ordered_query2559
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 38 41 8
        65 2 2 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0909 ordered_query2755
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 41 38 8
        77 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0912 ordered_query2554
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0513_2091 :
    rowColumnCheck integerGrams directData pair0513 2091 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair2091
    2091 pair_query2091.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair2091
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair2091
      8 13 48 51 0
      0 0 0 0
      pair_query0513.permutations pair_query2091.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair2091
        513 2091 12 2 10 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query2091
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 48 51 13
        93 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0584 ordered_query3430
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 51 48 13
        81 2 8 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0587 ordered_query3229
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 48 51 8
        81 2 2 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0919 ordered_query3425
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 51 48 8
        93 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0922 ordered_query3224
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0513_2236 :
    rowColumnCheck integerGrams directData pair0513 2236 = true := by
  apply row_decoded_column integerGrams directData pair0513 pair2236
    2236 pair_query2236.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0513 pair2236
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0513 pair2236
      8 13 58 61 0
      0 0 0 0
      pair_query0513.permutations pair_query2236.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0513 pair2236
        513 2236 12 2 10 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0513 pair_query2236
        holo_map012 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 58 61 13
        92 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0594 ordered_query4100
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 58 13
        80 2 8 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0597 ordered_query3899
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 58 61 8
        80 2 2 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0929 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 61 58 8
        92 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0932 ordered_query3894
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0514_0006 :
    rowColumnCheck integerGrams directData pair0514 6 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair0006
    6 pair_query0006.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair0006
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair0006
      8 14 0 6 0
      0 0 0 0
      pair_query0514.permutations pair_query0006.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair0006
        514 6 140 2 10 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query0006
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 6 14
        68 1 10 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0536 ordered_query0416
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0422 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 0 14
        200 2 20 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0542 ordered_query0014
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 0 6 8
        200 2 17 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0938 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 6 0 8
        68 1 32 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0944 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1280 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0514_0073 :
    rowColumnCheck integerGrams directData pair0514 73 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair0073
    73 pair_query0073.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair0073
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair0073
      8 14 1 7 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0514.permutations pair_query0073.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair0073
        514 73 140 2 10 8 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query0073
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 7 14
        76 2 10 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0537 ordered_query0483
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 1 14
        192 2 20 9 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0543 ordered_query0081
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 1 7 8
        192 2 18 25 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query0939 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 7 1 8
        76 2 26 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0945 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0514_0135 :
    rowColumnCheck integerGrams directData pair0514 135 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair0135
    135 pair_query0135.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair0135
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair0135
      8 14 2 4 0
      0 0 0 0
      pair_query0514.permutations pair_query0135.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair0135
        514 135 140 2 10 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query0135
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 4 14
        204 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0538 ordered_query0282
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 2 14
        64 1 20 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0540 ordered_query0148
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0802 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 2 4 8
        64 1 12 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0940 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0510 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 4 2 8
        204 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0942 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0514_0200 :
    rowColumnCheck integerGrams directData pair0514 200 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair0200
    200 pair_query0200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair0200
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair0200
      8 14 3 5 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0514.permutations pair_query0200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair0200
        514 200 140 2 10 9 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query0200
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 5 14
        196 2 10 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0539 ordered_query0349
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 3 14
        72 2 20 9 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0541 ordered_query0215
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 3 5 8
        72 2 18 25 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query0941 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 5 3 8
        196 2 26 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0943 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0514_0514 :
    rowColumnCheck integerGrams directData pair0514 514 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair0514
    514 pair_query0514.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair0514
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair0514
      8 14 8 14 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0514.permutations pair_query0514.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair0514
        514 514 140 2 10 10 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query0514
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 14 14
        0 0 8 14 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query0952
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 8 14
        140 2 20 20 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0550 ordered_query0550
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 8 14 8
        140 2 25 25 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query0946 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 14 8 8
        0 0 14 8 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0952 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0946 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0514_0573 :
    rowColumnCheck integerGrams directData pair0514 573 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair0573
    573 pair_query0573.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair0573
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair0573
      8 14 9 15 0
      0 0 0 0
      pair_query0514.permutations pair_query0573.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair0573
        514 573 140 2 10 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query0573
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 15 14
        8 1 2 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query1019
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 9 14
        132 2 20 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0551 ordered_query0617
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 9 15 8
        132 2 26 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0947 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 15 9 8
        8 1 23 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0953 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0932 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0514_0627 :
    rowColumnCheck integerGrams directData pair0514 627 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair0627
    627 pair_query0627.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair0627
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair0627
      8 14 10 12 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query0514.permutations pair_query0627.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair0627
        514 627 140 2 10 11 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query0627
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 12 14
        136 1 2 3 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query0818
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 10 14
        4 1 20 22 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0548 ordered_query0684
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0822 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 10 12 8
        4 1 32 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0948 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 12 10 8
        136 1 13 12 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query0950 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0532 (by decide +kernel))
  · exact scalar047_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0514_0684 :
    rowColumnCheck integerGrams directData pair0514 684 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair0684
    684 pair_query0684.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair0684
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair0684
      8 14 11 13 0
      0 0 0 0
      pair_query0514.permutations pair_query0684.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair0684
        514 684 140 2 10 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query0684
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 13 14
        128 1 2 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query0885
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 11 14
        12 2 20 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0549 ordered_query0751
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 11 13 8
        12 2 26 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0949 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 13 11 8
        128 1 23 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0951 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0932 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0514_1055 :
    rowColumnCheck integerGrams directData pair0514 1055 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair1055
    1055 pair_query1055.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair1055
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair1055
      8 14 18 20 0
      0 0 0 0
      pair_query0514.permutations pair_query1055.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair1055
        514 1055 140 2 10 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query1055
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 18 20 14
        206 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0554 ordered_query1354
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 18 14
        66 2 8 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query1220
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 18 20 8
        66 2 3 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0956 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 20 18 8
        206 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0958 ordered_query1214
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0514_1377 :
    rowColumnCheck integerGrams directData pair0514 1377 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair1377
    1377 pair_query1377.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair1377
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair1377
      8 14 25 27 0
      0 0 0 0
      pair_query0514.permutations pair_query1377.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair1377
        514 1377 140 2 10 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query1377
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 25 27 14
        238 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0561 ordered_query1823
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 25 14
        98 2 8 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query1689
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 25 27 8
        98 2 3 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0963 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 27 25 8
        238 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0965 ordered_query1683
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0514_1650 :
    rowColumnCheck integerGrams directData pair0514 1650 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair1650
    1650 pair_query1650.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair1650
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair1650
      8 14 32 34 0
      0 0 0 0
      pair_query0514.permutations pair_query1650.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair1650
        514 1650 140 2 10 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query1650
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 32 34 14
        236 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0568 ordered_query2292
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 32 14
        96 2 8 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query2158
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 32 34 8
        96 2 3 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0970 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 34 32 8
        236 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0972 ordered_query2152
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0514_1874 :
    rowColumnCheck integerGrams directData pair0514 1874 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair1874
    1874 pair_query1874.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair1874
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair1874
      8 14 39 41 0
      0 0 0 0
      pair_query0514.permutations pair_query1874.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair1874
        514 1874 140 2 10 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query1874
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 39 41 14
        205 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0575 ordered_query2761
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 41 39 14
        65 2 8 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0577 ordered_query2627
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 39 41 8
        65 2 3 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0977 ordered_query2755
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 41 39 8
        205 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0979 ordered_query2621
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0514_2109 :
    rowColumnCheck integerGrams directData pair0514 2109 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair2109
    2109 pair_query2109.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair2109
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair2109
      8 14 49 51 0
      0 0 0 0
      pair_query0514.permutations pair_query2109.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair2109
        514 2109 140 2 10 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query2109
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 49 51 14
        221 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0585 ordered_query3431
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 51 49 14
        81 2 8 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0587 ordered_query3297
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 49 51 8
        81 2 3 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0987 ordered_query3425
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 51 49 8
        221 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0989 ordered_query3291
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0514_2244 :
    rowColumnCheck integerGrams directData pair0514 2244 = true := by
  apply row_decoded_column integerGrams directData pair0514 pair2244
    2244 pair_query2244.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0514 pair2244
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0514 pair2244
      8 14 59 61 0
      0 0 0 0
      pair_query0514.permutations pair_query2244.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0514 pair2244
        514 2244 140 2 10 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0514 pair_query2244
        holo_map140 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 59 61 14
        220 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0595 ordered_query4101
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 59 14
        80 2 8 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0597 ordered_query3967
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 59 61 8
        80 2 3 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0997 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 61 59 8
        220 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0999 ordered_query3961
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0515_0007 :
    rowColumnCheck integerGrams directData pair0515 7 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair0007
    7 pair_query0007.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair0007
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair0007
      8 15 0 7 0
      0 0 0 0
      pair_query0515.permutations pair_query0007.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair0007
        515 7 132 2 10 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query0007
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 7 15
        68 1 10 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0536 ordered_query0484
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0423 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 0 15
        192 2 20 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0543 ordered_query0015
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 0 7 8
        192 2 17 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1005 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 7 0 8
        68 1 33 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1012 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1320 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0515_0072 :
    rowColumnCheck integerGrams directData pair0515 72 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair0072
    72 pair_query0072.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair0072
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair0072
      8 15 1 6 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0515.permutations pair_query0072.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair0072
        515 72 132 2 10 9 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query0072
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 6 15
        76 2 10 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0537 ordered_query0417
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 1 15
        200 2 20 8 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0542 ordered_query0082
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 1 6 8
        200 2 19 25 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1006 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 6 1 8
        76 2 27 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1011 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0515_0136 :
    rowColumnCheck integerGrams directData pair0515 136 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair0136
    136 pair_query0136.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair0136
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair0136
      8 15 2 5 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0515.permutations pair_query0136.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair0136
        515 136 132 2 10 8 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query0136
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 5 15
        204 2 10 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0538 ordered_query0350
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 2 15
        72 2 20 8 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0541 ordered_query0149
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 2 5 8
        72 2 19 25 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1007 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 5 2 8
        204 2 27 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1010 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0515_0199 :
    rowColumnCheck integerGrams directData pair0515 199 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair0199
    199 pair_query0199.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair0199
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair0199
      8 15 3 4 0
      0 0 0 0
      pair_query0515.permutations pair_query0199.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair0199
        515 199 132 2 10 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query0199
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 4 15
        196 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0539 ordered_query0283
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 3 15
        64 1 20 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0540 ordered_query0216
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0803 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 3 4 8
        64 1 13 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1008 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 4 3 8
        196 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1009 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0515_0515 :
    rowColumnCheck integerGrams directData pair0515 515 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair0515
    515 pair_query0515.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair0515
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair0515
      8 15 8 15 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0515.permutations pair_query0515.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair0515
        515 515 132 2 10 10 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query0515
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 15 15
        0 0 8 15 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query1020
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 8 15
        132 2 20 20 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0551 ordered_query0551
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 8 15 8
        132 2 25 25 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1013 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 15 8 8
        0 0 15 8 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1020 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1013 (by decide +kernel))
  · exact scalar047_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0515_0572 :
    rowColumnCheck integerGrams directData pair0515 572 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair0572
    572 pair_query0572.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair0572
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair0572
      8 15 9 14 0
      0 0 0 0
      pair_query0515.permutations pair_query0572.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair0572
        515 572 132 2 10 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query0572
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 14 15
        8 1 2 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query0953
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 9 15
        140 2 20 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0550 ordered_query0618
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 9 14 8
        140 2 27 25 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1014 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 14 9 8
        8 1 33 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1019 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1332 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0515_0628 :
    rowColumnCheck integerGrams directData pair0515 628 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair0628
    628 pair_query0628.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair0628
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair0628
      8 15 10 13 0
      0 0 0 0
      pair_query0515.permutations pair_query0628.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair0628
        515 628 132 2 10 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query0628
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 13 15
        136 1 2 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query0886
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 10 15
        12 2 20 22 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0549 ordered_query0685
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 10 13 8
        12 2 27 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1015 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 13 10 8
        136 1 33 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1018 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1332 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0515_0683 :
    rowColumnCheck integerGrams directData pair0515 683 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair0683
    683 pair_query0683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair0683
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (57733260208285083762609634365 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 56544334180757666293273558335))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair0683
      8 15 11 12 (-184442809528552495319483134050)
      57733260208285083762609634365 (-12648297200492626168200029325) (-12648297200492626168200029325) 56544334180757666293273558335
      pair_query0515.permutations pair_query0683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair0683
        515 683 132 2 10 11 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query0683
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 12 15
        128 1 2 3 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query0819
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 11 15
        4 1 20 23 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0548 ordered_query0752
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0823 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 11 12 8
        4 1 33 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1016 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 12 11 8
        128 1 13 12 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1017 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0532 (by decide +kernel))
  · exact scalar047_02

theorem coefficient_0515_1103 :
    rowColumnCheck integerGrams directData pair0515 1103 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair1103
    1103 pair_query1103.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair1103
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair1103
      8 15 19 20 0
      0 0 0 0
      pair_query0515.permutations pair_query1103.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair1103
        515 1103 132 2 10 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query1103
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 19 20 15
        198 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0555 ordered_query1355
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 19 15
        66 2 8 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query1288
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 19 20 8
        66 2 4 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1024 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 20 19 8
        198 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1025 ordered_query1281
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0515_1418 :
    rowColumnCheck integerGrams directData pair0515 1418 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair1418
    1418 pair_query1418.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair1418
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair1418
      8 15 26 27 0
      0 0 0 0
      pair_query0515.permutations pair_query1418.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair1418
        515 1418 132 2 10 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query1418
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 26 27 15
        230 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0562 ordered_query1824
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 26 15
        98 2 8 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query1757
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 26 27 8
        98 2 4 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1031 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 27 26 8
        230 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1032 ordered_query1750
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0515_1684 :
    rowColumnCheck integerGrams directData pair0515 1684 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair1684
    1684 pair_query1684.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair1684
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair1684
      8 15 33 34 0
      0 0 0 0
      pair_query0515.permutations pair_query1684.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair1684
        515 1684 132 2 10 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query1684
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 33 34 15
        228 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0569 ordered_query2293
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 33 15
        96 2 8 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query2226
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 33 34 8
        96 2 4 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1038 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 34 33 8
        228 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1039 ordered_query2219
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0515_1901 :
    rowColumnCheck integerGrams directData pair0515 1901 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair1901
    1901 pair_query1901.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair1901
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair1901
      8 15 40 41 0
      0 0 0 0
      pair_query0515.permutations pair_query1901.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair1901
        515 1901 132 2 10 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query1901
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 40 41 15
        197 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0576 ordered_query2762
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 41 40 15
        65 2 8 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0577 ordered_query2695
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 40 41 8
        65 2 4 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1045 ordered_query2755
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 41 40 8
        197 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1046 ordered_query2688
        mixed_map197 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0515_2126 :
    rowColumnCheck integerGrams directData pair0515 2126 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair2126
    2126 pair_query2126.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair2126
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair2126
      8 15 50 51 0
      0 0 0 0
      pair_query0515.permutations pair_query2126.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair2126
        515 2126 132 2 10 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query2126
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 50 51 15
        213 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0586 ordered_query3432
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 51 50 15
        81 2 8 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0587 ordered_query3365
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 50 51 8
        81 2 4 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1055 ordered_query3425
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 51 50 8
        213 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1056 ordered_query3358
        mixed_map213 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0515_2251 :
    rowColumnCheck integerGrams directData pair0515 2251 = true := by
  apply row_decoded_column integerGrams directData pair0515 pair2251
    2251 pair_query2251.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0515 pair2251
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0515 pair2251
      8 15 60 61 0
      0 0 0 0
      pair_query0515.permutations pair_query2251.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0515 pair2251
        515 2251 132 2 10 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0515 pair_query2251
        holo_map132 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 60 61 15
        212 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0596 ordered_query4102
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 60 15
        80 2 8 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0597 ordered_query4035
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 60 61 8
        80 2 4 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1065 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 61 60 8
        212 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1066 ordered_query4028
        mixed_map212 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0516_0021 :
    rowColumnCheck integerGrams directData pair0516 21 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair0021
    21 pair_query0021.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair0021
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair0021
      8 16 0 21 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query0516.permutations pair_query0021.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair0021
        516 21 70 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query0021
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 21 16
        68 1 10 14 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query0536 ordered_query1423
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 0 16
        2 1 5 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query0557 ordered_query0016
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 0 21 8
        2 1 10 15 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query1072 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 21 0 8
        68 1 4 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query1093 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0160 (by decide +kernel))
  · exact scalar030_05

theorem coefficient_0516_0280 :
    rowColumnCheck integerGrams directData pair0516 280 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair0280
    280 pair_query0280.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair0280
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair0280
      8 16 4 22 0
      0 0 0 0
      pair_query0516.permutations pair_query0280.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair0280
        516 280 70 2 1 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query0280
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 22 16
        64 1 20 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0540 ordered_query1490
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0814 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 4 16
        6 2 8 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0558 ordered_query0284
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 4 22 8
        6 2 10 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1076 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 22 4 8
        64 1 4 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1094 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0190 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0516_0516 :
    rowColumnCheck integerGrams directData pair0516 516 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair0516
    516 pair_query0516.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair0516
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair0516
      8 16 8 16 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query0516.permutations pair_query0516.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair0516
        516 516 70 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query0516
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 16 16
        0 0 8 16 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0544 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 8 16
        70 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0552 ordered_query0552
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 8 16 8
        70 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query1080 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 8 8
        0 0 16 8 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query1088 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1080 (by decide +kernel))
  · exact scalar030_07

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0516_0575 :
    rowColumnCheck integerGrams directData pair0516 575 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair0575
    575 pair_query0575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair0575
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair0575
      8 16 9 17 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0516.permutations pair_query0575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair0575
        516 575 70 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query0575
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 17 16
        8 1 2 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query1155
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 17 9 16
        78 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0553 ordered_query0619
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 9 17 8
        78 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1081 ordered_query1147
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 17 9 8
        8 1 4 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1089 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0172 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0516_0633 :
    rowColumnCheck integerGrams directData pair0516 633 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair0633
    633 pair_query0633.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair0633
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair0633
      8 16 10 18 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0516.permutations pair_query0633.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair0633
        516 633 70 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query0633
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 18 16
        136 1 2 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query1222
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 18 10 16
        206 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0554 ordered_query0686
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 10 18 8
        206 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1082 ordered_query1214
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 18 10 8
        136 1 4 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1090 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0172 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0516_0690 :
    rowColumnCheck integerGrams directData pair0516 690 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair0690
    690 pair_query0690.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair0690
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair0690
      8 16 11 19 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0516.permutations pair_query0690.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair0690
        516 690 70 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query0690
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 19 16
        128 1 2 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query1289
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 19 11 16
        198 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0555 ordered_query0753
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 11 19 8
        198 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1083 ordered_query1281
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 19 11 8
        128 1 4 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1091 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0172 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0516_0746 :
    rowColumnCheck integerGrams directData pair0516 746 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair0746
    746 pair_query0746.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair0746
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair0746
      8 16 12 20 0
      0 0 0 0
      pair_query0516.permutations pair_query0746.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair0746
        516 746 70 2 1 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query0746
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 20 16
        4 1 20 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0548 ordered_query1356
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0814 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 12 16
        66 2 8 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query0820
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 12 20 8
        66 2 10 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1084 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 20 12 8
        4 1 4 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1092 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0190 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0516_1300 :
    rowColumnCheck integerGrams directData pair0516 1300 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair1300
    1300 pair_query1300.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair1300
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair1300
      8 16 23 35 0
      0 0 0 0
      pair_query0516.permutations pair_query1300.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair1300
        516 1300 70 2 1 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query1300
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 23 35 16
        102 2 1 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0559 ordered_query2361
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 23 16
        32 1 5 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query1557
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 23 35 8
        32 1 30 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1095 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 35 23 8
        102 2 20 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1107 ordered_query1549
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0516_1467 :
    rowColumnCheck integerGrams directData pair0516 1467 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair1467
    1467 pair_query1467.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair1467
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair1467
      8 16 27 36 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0516.permutations pair_query1467.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair1467
        516 1467 70 2 1 12 14
        1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query1467
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 36 16
        98 2 8 25 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query2428
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 36 27 16
        36 2 8 21 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0572 ordered_query1825
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 27 36 8
        36 2 24 19 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1099 ordered_query2420
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 36 27 8
        98 2 20 19 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1108 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0516_1500 :
    rowColumnCheck integerGrams directData pair0516 1500 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair1500
    1500 pair_query1500.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair1500
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair1500
      8 16 28 30 0
      0 0 0 0
      pair_query0516.permutations pair_query1500.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair1500
        516 1500 70 2 1 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query1500
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 30 16
        34 1 5 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query2026
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 30 28 16
        100 2 1 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0566 ordered_query1892
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 28 30 8
        100 2 24 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1100 ordered_query2018
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 30 28 8
        34 1 20 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1102 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0815 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0516_1542 :
    rowColumnCheck integerGrams directData pair0516 1542 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair1542
    1542 pair_query1542.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair1542
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair1542
      8 16 29 34 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0516.permutations pair_query1542.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair1542
        516 1542 70 2 1 13 14
        1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query1542
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 29 34 16
        38 2 8 25 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0565 ordered_query2294
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 29 16
        96 2 8 21 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0570 ordered_query1959
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 29 34 8
        96 2 24 19 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1101 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 34 29 8
        38 2 20 19 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1106 ordered_query1951
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0516_1955 :
    rowColumnCheck integerGrams directData pair0516 1955 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair1955
    1955 pair_query1955.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair1955
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair1955
      8 16 42 44 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0516.permutations pair_query1955.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair1955
        516 1955 70 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query1955
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 42 44 16
        1 1 5 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0578 ordered_query2964
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 44 42 16
        71 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0580 ordered_query2830
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 42 44 8
        71 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1114 ordered_query2956
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 44 42 8
        1 1 7 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1116 ordered_query2822
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0295 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0516_2160 :
    rowColumnCheck integerGrams directData pair0516 2160 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair2160
    2160 pair_query2160.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair2160
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair2160
      8 16 52 54 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0516.permutations pair_query2160.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair2160
        516 2160 70 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query2160
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 54 16
        17 1 5 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0588 ordered_query3634
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 54 52 16
        87 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0590 ordered_query3500
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 52 54 8
        87 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1124 ordered_query3626
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 54 52 8
        17 1 7 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1126 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0295 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0516_2265 :
    rowColumnCheck integerGrams directData pair0516 2265 = true := by
  apply row_decoded_column integerGrams directData pair0516 pair2265
    2265 pair_query2265.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0516 pair2265
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0516 pair2265
      8 16 62 64 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0516.permutations pair_query2265.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0516 pair2265
        516 2265 70 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0516 pair_query2265
        holo_map070 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 64 16
        16 1 5 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0598 ordered_query4304
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 64 62 16
        86 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0600 ordered_query4170
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 62 64 8
        86 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1134 ordered_query4296
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 64 62 8
        16 1 7 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1136 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0295 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0517_0087 :
    rowColumnCheck integerGrams directData pair0517 87 = true := by
  apply row_decoded_column integerGrams directData pair0517 pair0087
    87 pair_query0087.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair0087
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0517 pair0087
      8 17 1 21 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0517.permutations pair_query0087.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0517 pair0087
        517 87 78 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0517 pair_query0087
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 21 17
        76 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0537 ordered_query1424
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 1 17
        2 1 5 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query0084
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 1 21 8
        2 1 11 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1140 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0455 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 21 1 8
        76 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1160 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
  · exact scalar030_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0517_0342 :
    rowColumnCheck integerGrams directData pair0517 342 = true := by
  apply row_decoded_column integerGrams directData pair0517 pair0342
    342 pair_query0342.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair0342
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0517 pair0342
      8 17 5 22 0
      0 0 0 0
      pair_query0517.permutations pair_query0342.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0517 pair0342
        517 342 78 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0517 pair_query0342
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 22 17
        72 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0541 ordered_query1491
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 5 17
        6 2 8 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0558 ordered_query0352
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 5 22 8
        6 2 11 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1144 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 22 5 8
        72 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1161 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0517_0517 :
    rowColumnCheck integerGrams directData pair0517 517 = true := by
  apply row_decoded_column integerGrams directData pair0517 pair0517
    517 pair_query0517.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair0517
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0517 pair0517
      8 17 8 17 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0517.permutations pair_query0517.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0517 pair0517
        517 517 78 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0517 pair_query0517
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 17 17
        0 0 8 17 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query1156
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 17 8 17
        78 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0553 ordered_query0553
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 8 17 8
        78 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1147 ordered_query1147
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 17 8 8
        0 0 17 8 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1156 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1147 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0517_0574 :
    rowColumnCheck integerGrams directData pair0517 574 = true := by
  apply row_decoded_column integerGrams directData pair0517 pair0574
    574 pair_query0574.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair0574
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0517 pair0574
      8 17 9 16 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0517.permutations pair_query0574.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0517 pair0574
        517 574 78 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0517 pair_query0574
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 16 17
        8 1 2 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query1089
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 9 17
        70 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0552 ordered_query0620
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 9 16 8
        70 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1148 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 16 9 8
        8 1 14 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1155 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0572 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0517_0634 :
    rowColumnCheck integerGrams directData pair0517 634 = true := by
  apply row_decoded_column integerGrams directData pair0517 pair0634
    634 pair_query0634.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair0634
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0517 pair0634
      8 17 10 19 0
      0 0 0 0
      pair_query0517.permutations pair_query0634.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0517 pair0634
        517 634 78 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0517 pair_query0634
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 19 17
        136 1 2 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query1290
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 19 10 17
        198 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0555 ordered_query0687
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 10 19 8
        198 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1149 ordered_query1281
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 19 10 8
        136 1 24 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1158 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0972 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0517_0689 :
    rowColumnCheck integerGrams directData pair0517 689 = true := by
  apply row_decoded_column integerGrams directData pair0517 pair0689
    689 pair_query0689.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair0689
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0517 pair0689
      8 17 11 18 0
      0 0 0 0
      pair_query0517.permutations pair_query0689.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0517 pair0689
        517 689 78 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0517 pair_query0689
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 18 17
        128 1 2 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query1223
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 18 11 17
        206 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0554 ordered_query0754
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 11 18 8
        206 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1150 ordered_query1214
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 18 11 8
        128 1 34 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1157 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1372 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0517_0800 :
    rowColumnCheck integerGrams directData pair0517 800 = true := by
  apply row_decoded_column integerGrams directData pair0517 pair0800
    800 pair_query0800.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair0800
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0517 pair0800
      8 17 13 20 0
      0 0 0 0
      pair_query0517.permutations pair_query0800.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0517 pair0800
        517 800 78 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0517 pair_query0800
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 20 17
        12 2 20 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0549 ordered_query1357
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 13 17
        66 2 8 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query0888
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 13 20 8
        66 2 11 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1152 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 20 13 8
        12 2 2 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1159 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0517_1343 :
    rowColumnCheck integerGrams directData pair0517 1343 = true := by
  apply row_decoded_column integerGrams directData pair0517 pair1343
    1343 pair_query1343.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair1343
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0517 pair1343
      8 17 24 35 0
      0 0 0 0
      pair_query0517.permutations pair_query1343.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0517 pair1343
        517 1343 78 3 1 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0517 pair_query1343
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 24 35 17
        110 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0560 ordered_query2362
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 24 17
        32 1 5 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query1625
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 24 35 8
        32 1 31 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1163 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 35 24 8
        110 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1174 ordered_query1616
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0517_1501 :
    rowColumnCheck integerGrams directData pair0517 1501 = true := by
  apply row_decoded_column integerGrams directData pair0517 pair1501
    1501 pair_query1501.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0517 pair1501
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0517 pair1501
      8 17 28 31 0
      0 0 0 0
      pair_query0517.permutations pair_query1501.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0517 pair1501
        517 1501 78 3 1 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0517 pair_query1501
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 31 17
        34 1 5 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query2094
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 31 28 17
        108 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0567 ordered_query1893
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 28 31 8
        108 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1167 ordered_query2085
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 31 28 8
        34 1 21 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1170 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0855 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0518_0152 :
    rowColumnCheck integerGrams directData pair0518 152 = true := by
  apply row_decoded_column integerGrams directData pair0518 pair0152
    152 pair_query0152.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair0152
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0518 pair0152
      8 18 2 21 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0518.permutations pair_query0152.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0518 pair0152
        518 152 206 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0518 pair_query0152
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 21 18
        204 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0538 ordered_query1425
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 2 18
        2 1 5 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query0152
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 2 21 8
        2 1 12 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1208 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 21 2 8
        204 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1227 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0518_0403 :
    rowColumnCheck integerGrams directData pair0518 403 = true := by
  apply row_decoded_column integerGrams directData pair0518 pair0403
    403 pair_query0403.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair0403
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0518 pair0403
      8 18 6 22 0
      0 0 0 0
      pair_query0518.permutations pair_query0403.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0518 pair0403
        518 403 206 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0518 pair_query0403
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 22 18
        200 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0542 ordered_query1492
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 6 18
        6 2 8 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0558 ordered_query0420
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 6 22 8
        6 2 12 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1212 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 22 6 8
        200 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1228 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0518_0518 :
    rowColumnCheck integerGrams directData pair0518 518 = true := by
  apply row_decoded_column integerGrams directData pair0518 pair0518
    518 pair_query0518.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair0518
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0518 pair0518
      8 18 8 18 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0518.permutations pair_query0518.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0518 pair0518
        518 518 206 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0518 pair_query0518
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 18 18
        0 0 8 18 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query1224
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 18 8 18
        206 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0554 ordered_query0554
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 8 18 8
        206 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1214 ordered_query1214
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 18 8 8
        0 0 18 8 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1224 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1214 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0518_0577 :
    rowColumnCheck integerGrams directData pair0518 577 = true := by
  apply row_decoded_column integerGrams directData pair0518 pair0577
    577 pair_query0577.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair0577
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0518 pair0577
      8 18 9 19 0
      0 0 0 0
      pair_query0518.permutations pair_query0577.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0518 pair0577
        518 577 206 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0518 pair_query0577
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 19 18
        8 1 2 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query1291
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 19 9 18
        198 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0555 ordered_query0621
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 9 19 8
        198 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1215 ordered_query1281
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 19 9 8
        8 1 24 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1225 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0972 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0518_0631 :
    rowColumnCheck integerGrams directData pair0518 631 = true := by
  apply row_decoded_column integerGrams directData pair0518 pair0631
    631 pair_query0631.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair0631
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0518 pair0631
      8 18 10 16 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0518.permutations pair_query0631.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0518 pair0631
        518 631 206 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0518 pair_query0631
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 16 18
        136 1 2 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query1090
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 10 18
        70 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0552 ordered_query0688
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 10 16 8
        70 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1216 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 16 10 8
        136 1 14 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1222 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0572 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0518_0688 :
    rowColumnCheck integerGrams directData pair0518 688 = true := by
  apply row_decoded_column integerGrams directData pair0518 pair0688
    688 pair_query0688.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair0688
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0518 pair0688
      8 18 11 17 0
      0 0 0 0
      pair_query0518.permutations pair_query0688.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0518 pair0688
        518 688 206 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0518 pair_query0688
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 17 18
        128 1 2 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query1157
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 17 11 18
        78 3 1 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0553 ordered_query0755
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 11 17 8
        78 3 9 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1217 ordered_query1147
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 17 11 8
        128 1 24 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1223 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0972 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0518_0853 :
    rowColumnCheck integerGrams directData pair0518 853 = true := by
  apply row_decoded_column integerGrams directData pair0518 pair0853
    853 pair_query0853.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair0853
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0518 pair0853
      8 18 14 20 0
      0 0 0 0
      pair_query0518.permutations pair_query0853.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0518 pair0853
        518 853 206 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0518 pair_query0853
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 20 18
        140 2 20 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0550 ordered_query1358
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 14 18
        66 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query0956
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 14 20 8
        66 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1220 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 20 14 8
        140 2 2 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1226 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0518_1385 :
    rowColumnCheck integerGrams directData pair0518 1385 = true := by
  apply row_decoded_column integerGrams directData pair0518 pair1385
    1385 pair_query1385.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair1385
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0518 pair1385
      8 18 25 35 0
      0 0 0 0
      pair_query0518.permutations pair_query1385.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0518 pair1385
        518 1385 206 3 1 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0518 pair_query1385
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 25 35 18
        238 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0561 ordered_query2363
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 25 18
        32 1 5 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query1693
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 25 35 8
        32 1 32 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1231 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 35 25 8
        238 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1241 ordered_query1683
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0518_1502 :
    rowColumnCheck integerGrams directData pair0518 1502 = true := by
  apply row_decoded_column integerGrams directData pair0518 pair1502
    1502 pair_query1502.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0518 pair1502
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0518 pair1502
      8 18 28 32 0
      0 0 0 0
      pair_query0518.permutations pair_query1502.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0518 pair1502
        518 1502 206 3 1 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0518 pair_query1502
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 32 18
        34 1 5 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query2162
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 32 28 18
        236 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0568 ordered_query1894
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 28 32 8
        236 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1234 ordered_query2152
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 32 28 8
        34 1 22 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1238 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0895 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0519_0216 :
    rowColumnCheck integerGrams directData pair0519 216 = true := by
  apply row_decoded_column integerGrams directData pair0519 pair0216
    216 pair_query0216.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair0216
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0519 pair0216
      8 19 3 21 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0519.permutations pair_query0216.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0519 pair0216
        519 216 198 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0519 pair_query0216
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 21 19
        196 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0539 ordered_query1426
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 3 19
        2 1 5 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query0220
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 3 21 8
        2 1 13 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1276 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 21 3 8
        196 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1294 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0519_0463 :
    rowColumnCheck integerGrams directData pair0519 463 = true := by
  apply row_decoded_column integerGrams directData pair0519 pair0463
    463 pair_query0463.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair0463
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0519 pair0463
      8 19 7 22 0
      0 0 0 0
      pair_query0519.permutations pair_query0463.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0519 pair0463
        519 463 198 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0519 pair_query0463
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 22 19
        192 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0543 ordered_query1493
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 7 19
        6 2 8 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0558 ordered_query0488
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 7 22 8
        6 2 13 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1280 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 22 7 8
        192 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1295 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0519_0519 :
    rowColumnCheck integerGrams directData pair0519 519 = true := by
  apply row_decoded_column integerGrams directData pair0519 pair0519
    519 pair_query0519.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair0519
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0519 pair0519
      8 19 8 19 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0519.permutations pair_query0519.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0519 pair0519
        519 519 198 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0519 pair_query0519
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 19 19
        0 0 8 19 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 19 8 19
        198 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0555 ordered_query0555
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 8 19 8
        198 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1281 ordered_query1281
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 8 8
        0 0 19 8 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1292 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1281 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0519_0576 :
    rowColumnCheck integerGrams directData pair0519 576 = true := by
  apply row_decoded_column integerGrams directData pair0519 pair0576
    576 pair_query0576.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair0576
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0519 pair0576
      8 19 9 18 0
      0 0 0 0
      pair_query0519.permutations pair_query0576.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0519 pair0576
        519 576 198 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0519 pair_query0576
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 18 19
        8 1 2 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query1225
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 18 9 19
        206 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0554 ordered_query0622
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 9 18 8
        206 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1282 ordered_query1214
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 18 9 8
        8 1 34 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1291 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1372 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0519_0632 :
    rowColumnCheck integerGrams directData pair0519 632 = true := by
  apply row_decoded_column integerGrams directData pair0519 pair0632
    632 pair_query0632.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair0632
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0519 pair0632
      8 19 10 17 0
      0 0 0 0
      pair_query0519.permutations pair_query0632.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0519 pair0632
        519 632 198 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0519 pair_query0632
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 17 19
        136 1 2 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query1158
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 17 10 19
        78 3 1 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0553 ordered_query0689
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 10 17 8
        78 3 10 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1283 ordered_query1147
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 17 10 8
        136 1 34 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1290 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1372 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0519_0687 :
    rowColumnCheck integerGrams directData pair0519 687 = true := by
  apply row_decoded_column integerGrams directData pair0519 pair0687
    687 pair_query0687.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair0687
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0519 pair0687
      8 19 11 16 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0519.permutations pair_query0687.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0519 pair0687
        519 687 198 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0519 pair_query0687
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 16 19
        128 1 2 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query1091
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 11 19
        70 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0552 ordered_query0756
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 11 16 8
        70 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1284 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 16 11 8
        128 1 14 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1289 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0572 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0519_0905 :
    rowColumnCheck integerGrams directData pair0519 905 = true := by
  apply row_decoded_column integerGrams directData pair0519 pair0905
    905 pair_query0905.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair0905
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0519 pair0905
      8 19 15 20 0
      0 0 0 0
      pair_query0519.permutations pair_query0905.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0519 pair0905
        519 905 198 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0519 pair_query0905
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 20 19
        132 2 20 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0551 ordered_query1359
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 15 19
        66 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query1024
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 15 20 8
        66 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1288 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 20 15 8
        132 2 2 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1293 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0519_1426 :
    rowColumnCheck integerGrams directData pair0519 1426 = true := by
  apply row_decoded_column integerGrams directData pair0519 pair1426
    1426 pair_query1426.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair1426
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0519 pair1426
      8 19 26 35 0
      0 0 0 0
      pair_query0519.permutations pair_query1426.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0519 pair1426
        519 1426 198 3 1 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0519 pair_query1426
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 26 35 19
        230 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0562 ordered_query2364
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 26 19
        32 1 5 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query1761
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 26 35 8
        32 1 33 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1299 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 35 26 8
        230 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1308 ordered_query1750
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0519_1503 :
    rowColumnCheck integerGrams directData pair0519 1503 = true := by
  apply row_decoded_column integerGrams directData pair0519 pair1503
    1503 pair_query1503.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0519 pair1503
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0519 pair1503
      8 19 28 33 0
      0 0 0 0
      pair_query0519.permutations pair_query1503.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0519 pair1503
        519 1503 198 3 1 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0519 pair_query1503
        holo_map198 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 33 19
        34 1 5 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query2230
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 33 28 19
        228 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0569 ordered_query1895
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 28 33 8
        228 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1301 ordered_query2219
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 33 28 8
        34 1 23 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1306 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0935 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0520_0022 :
    rowColumnCheck integerGrams directData pair0520 22 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair0022
    22 pair_query0022.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair0022
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair0022
      8 20 0 22 0
      0 0 0 0
      pair_query0520.permutations pair_query0022.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair0022
        520 22 66 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query0022
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 22 20
        68 1 10 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0536 ordered_query1494
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 0 20
        6 2 8 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0558 ordered_query0020
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 0 22 8
        6 2 17 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1340 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 22 0 8
        68 1 24 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1362 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0960 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0520_0279 :
    rowColumnCheck integerGrams directData pair0520 279 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair0279
    279 pair_query0279.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair0279
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair0279
      8 20 4 21 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0520.permutations pair_query0279.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair0279
        520 279 66 2 8 9 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query0279
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 21 20
        64 1 20 24 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0540 ordered_query1427
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0824 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 4 20
        2 1 5 4 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query0288
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 4 21 8
        2 1 14 15 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1344 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 21 4 8
        64 1 34 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1361 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1390 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0520_0520 :
    rowColumnCheck integerGrams directData pair0520 520 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair0520
    520 pair_query0520.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair0520
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair0520
      8 20 8 20 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0520.permutations pair_query0520.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair0520
        520 520 66 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query0520
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 20 20
        0 0 8 20 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 8 20
        66 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query0556
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 8 20 8
        66 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1348 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 8 8
        0 0 20 8 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1360 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1348 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0520_0742 :
    rowColumnCheck integerGrams directData pair0520 742 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair0742
    742 pair_query0742.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair0742
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair0742
      8 20 12 16 0
      0 0 0 0
      pair_query0520.permutations pair_query0742.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair0742
        520 742 66 2 8 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query0742
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 16 20
        4 1 20 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0548 ordered_query1092
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0804 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 12 20
        70 2 1 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0552 ordered_query0824
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 12 16 8
        70 2 18 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1352 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 16 12 8
        4 1 14 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1356 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0590 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0520_0797 :
    rowColumnCheck integerGrams directData pair0520 797 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair0797
    797 pair_query0797.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair0797
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair0797
      8 20 13 17 0
      0 0 0 0
      pair_query0520.permutations pair_query0797.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair0797
        520 797 66 2 8 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query0797
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 17 20
        12 2 20 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0549 ordered_query1159
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 17 13 20
        78 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0553 ordered_query0891
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 13 17 8
        78 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1353 ordered_query1147
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 17 13 8
        12 2 11 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1357 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0520_0851 :
    rowColumnCheck integerGrams directData pair0520 851 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair0851
    851 pair_query0851.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair0851
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair0851
      8 20 14 18 0
      0 0 0 0
      pair_query0520.permutations pair_query0851.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair0851
        520 851 66 2 8 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query0851
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 18 20
        140 2 20 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0550 ordered_query1226
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 18 14 20
        206 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0554 ordered_query0958
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 14 18 8
        206 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1354 ordered_query1214
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 18 14 8
        140 2 11 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1358 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0520_0904 :
    rowColumnCheck integerGrams directData pair0520 904 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair0904
    904 pair_query0904.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair0904
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair0904
      8 20 15 19 0
      0 0 0 0
      pair_query0520.permutations pair_query0904.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair0904
        520 904 66 2 8 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query0904
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 19 20
        132 2 20 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0551 ordered_query1293
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 19 15 20
        198 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0555 ordered_query1025
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 15 19 8
        198 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1355 ordered_query1281
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 19 15 8
        132 2 11 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1359 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0520_1301 :
    rowColumnCheck integerGrams directData pair0520 1301 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair1301
    1301 pair_query1301.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair1301
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair1301
      8 20 23 36 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0520.permutations pair_query1301.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair1301
        520 1301 66 2 8 10 14
        (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query1301
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 23 36 20
        102 2 1 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0559 ordered_query2432
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 36 23 20
        36 2 8 20 28
        1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0572 ordered_query1561
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 23 36 8
        36 2 25 19 28
        (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1363 ordered_query2420
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 36 23 8
        102 2 22 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1376 ordered_query1549
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0520_1466 :
    rowColumnCheck integerGrams directData pair0520 1466 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair1466
    1466 pair_query1466.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair1466
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair1466
      8 20 27 35 0
      0 0 0 0
      pair_query0520.permutations pair_query1466.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair1466
        520 1466 66 2 8 13 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query1466
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 35 20
        98 2 8 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query2365
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 27 20
        32 1 5 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query1829
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 27 35 8
        32 1 34 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1367 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 35 27 8
        98 2 23 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1375 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0520_1504 :
    rowColumnCheck integerGrams directData pair0520 1504 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair1504
    1504 pair_query1504.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair1504
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair1504
      8 20 28 34 0
      0 0 0 0
      pair_query0520.permutations pair_query1504.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair1504
        520 1504 66 2 8 12 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query1504
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 34 20
        34 1 5 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query2298
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 28 20
        96 2 8 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query1896
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 28 34 8
        96 2 27 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1368 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 34 28 8
        34 1 24 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1374 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0975 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0520_1538 :
    rowColumnCheck integerGrams directData pair0520 1538 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair1538
    1538 pair_query1538.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair1538
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair1538
      8 20 29 30 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query0520.permutations pair_query1538.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair1538
        520 1538 66 2 8 11 14
        (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query1538
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 29 30 20
        38 2 8 24 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0565 ordered_query2030
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 30 29 20
        100 2 1 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0566 ordered_query1963
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 29 30 8
        100 2 26 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1369 ordered_query2018
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 30 29 8
        38 2 21 19 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1370 ordered_query1951
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
  · exact scalar030_01

theorem coefficient_0520_1979 :
    rowColumnCheck integerGrams directData pair0520 1979 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair1979
    1979 pair_query1979.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair1979
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair1979
      8 20 43 44 0
      0 0 0 0
      pair_query0520.permutations pair_query1979.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair1979
        520 1979 66 2 8 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query1979
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 43 44 20
        5 2 8 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0579 ordered_query2968
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 44 43 20
        71 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0580 ordered_query2901
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 43 44 8
        71 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1383 ordered_query2956
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 44 43 8
        5 2 5 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1384 ordered_query2889
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0520_2174 :
    rowColumnCheck integerGrams directData pair0520 2174 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair2174
    2174 pair_query2174.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair2174
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair2174
      8 20 53 54 0
      0 0 0 0
      pair_query0520.permutations pair_query2174.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair2174
        520 2174 66 2 8 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query2174
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 53 54 20
        21 2 8 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0589 ordered_query3638
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 54 53 20
        87 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0590 ordered_query3571
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 53 54 8
        87 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1393 ordered_query3626
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 54 53 8
        21 2 5 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1394 ordered_query3559
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0520_2269 :
    rowColumnCheck integerGrams directData pair0520 2269 = true := by
  apply row_decoded_column integerGrams directData pair0520 pair2269
    2269 pair_query2269.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0520 pair2269
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0520 pair2269
      8 20 63 64 0
      0 0 0 0
      pair_query0520.permutations pair_query2269.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0520 pair2269
        520 2269 66 2 8 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0520 pair_query2269
        holo_map066 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 64 20
        20 2 8 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0599 ordered_query4308
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 64 63 20
        86 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0600 ordered_query4241
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 63 64 8
        86 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1403 ordered_query4296
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 64 63 8
        20 2 5 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1404 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0521_0016 :
    rowColumnCheck integerGrams directData pair0521 16 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair0016
    16 pair_query0016.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair0016
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair0016
      8 21 0 16 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0521.permutations pair_query0016.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair0016
        521 16 2 1 5 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query0016
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 16 21
        68 1 10 4 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0536 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0404 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 0 21
        70 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0552 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 16 8
        70 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query1407 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 0 8
        68 1 14 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query1423 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0560 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0521_0083 :
    rowColumnCheck integerGrams directData pair0521 83 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair0083
    83 pair_query0083.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair0083
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair0083
      8 21 1 17 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0521.permutations pair_query0083.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair0083
        521 83 2 1 5 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query0083
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 17 21
        76 2 10 2 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0537 ordered_query1160
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 17 1 21
        78 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0553 ordered_query0088
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 1 17 8
        78 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1408 ordered_query1147
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 17 1 8
        76 2 11 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1424 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0309 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0521_0149 :
    rowColumnCheck integerGrams directData pair0521 149 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair0149
    149 pair_query0149.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair0149
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair0149
      8 21 2 18 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0521.permutations pair_query0149.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair0149
        521 149 2 1 5 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query0149
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 18 21
        204 2 10 2 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0538 ordered_query1227
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 18 2 21
        206 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0554 ordered_query0155
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 2 18 8
        206 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1409 ordered_query1214
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 18 2 8
        204 2 11 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1425 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0309 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0521_0214 :
    rowColumnCheck integerGrams directData pair0521 214 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair0214
    214 pair_query0214.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair0214
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair0214
      8 21 3 19 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0521.permutations pair_query0214.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair0214
        521 214 2 1 5 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query0214
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 19 21
        196 2 10 2 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0539 ordered_query1294
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 19 3 21
        198 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0555 ordered_query0222
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 3 19 8
        198 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1410 ordered_query1281
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 19 3 8
        196 2 11 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1426 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0309 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0521_0278 :
    rowColumnCheck integerGrams directData pair0521 278 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair0278
    278 pair_query0278.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair0278
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair0278
      8 21 4 20 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0521.permutations pair_query0278.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair0278
        521 278 2 1 5 4 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query0278
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 20 21
        64 1 20 34 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0540 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0834 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 4 21
        66 2 8 9 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0556 ordered_query0289
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 4 20 8
        66 2 18 19 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query1411 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 4 8
        64 1 24 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1427 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0990 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0521_0521 :
    rowColumnCheck integerGrams directData pair0521 521 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair0521
    521 pair_query0521.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair0521
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair0521
      8 21 8 21 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0521.permutations pair_query0521.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair0521
        521 521 2 1 5 5 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query0521
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 21 21
        0 0 8 21 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 8 21
        2 1 5 5 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 21 8
        2 1 15 15 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 8 8
        0 0 21 8 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query1428 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1415 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0521_0748 :
    rowColumnCheck integerGrams directData pair0521 748 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair0748
    748 pair_query0748.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair0748
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair0748
      8 21 12 22 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0521.permutations pair_query0748.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair0748
        521 748 2 1 5 6 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query0748
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 22 21
        4 1 20 34 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0548 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0834 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 12 21
        6 2 8 9 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0558 ordered_query0825
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 12 22 8
        6 2 18 19 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query1419 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 12 8
        4 1 24 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1429 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0990 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0521_1295 :
    rowColumnCheck integerGrams directData pair0521 1295 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair1295
    1295 pair_query1295.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair1295
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair1295
      8 21 23 30 0
      0 0 0 0
      pair_query0521.permutations pair_query1295.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair1295
        521 1295 2 1 5 10 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query1295
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 23 30 21
        102 2 1 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0559 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 30 23 21
        100 2 1 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0566 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 30 8
        100 2 25 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1430 ordered_query2018
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 23 8
        102 2 21 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1437 ordered_query1549
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0521_1339 :
    rowColumnCheck integerGrams directData pair0521 1339 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair1339
    1339 pair_query1339.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair1339
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair1339
      8 21 24 31 0
      0 0 0 0
      pair_query0521.permutations pair_query1339.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair1339
        521 1339 2 1 5 11 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query1339
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 24 31 21
        110 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0560 ordered_query2098
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 31 24 21
        108 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0567 ordered_query1629
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 24 31 8
        108 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1431 ordered_query2085
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 31 24 8
        110 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1438 ordered_query1616
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0521_1382 :
    rowColumnCheck integerGrams directData pair0521 1382 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair1382
    1382 pair_query1382.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair1382
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair1382
      8 21 25 32 0
      0 0 0 0
      pair_query0521.permutations pair_query1382.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair1382
        521 1382 2 1 5 12 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query1382
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 25 32 21
        238 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0561 ordered_query2165
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 32 25 21
        236 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0568 ordered_query1696
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 25 32 8
        236 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1432 ordered_query2152
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 32 25 8
        238 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1439 ordered_query1683
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0521_1424 :
    rowColumnCheck integerGrams directData pair0521 1424 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair1424
    1424 pair_query1424.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair1424
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair1424
      8 21 26 33 0
      0 0 0 0
      pair_query0521.permutations pair_query1424.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair1424
        521 1424 2 1 5 13 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query1424
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 26 33 21
        230 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0562 ordered_query2232
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 33 26 21
        228 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0569 ordered_query1763
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 26 33 8
        228 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1433 ordered_query2219
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 33 26 8
        230 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1440 ordered_query1750
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0521_1465 :
    rowColumnCheck integerGrams directData pair0521 1465 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair1465
    1465 pair_query1465.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair1465
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair1465
      8 21 27 34 0
      0 0 0 0
      pair_query0521.permutations pair_query1465.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair1465
        521 1465 2 1 5 14 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query1465
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 34 21
        98 2 8 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query2299
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 27 21
        96 2 8 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query1830
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 27 34 8
        96 2 26 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1434 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 34 27 8
        98 2 22 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1441 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0521_1505 :
    rowColumnCheck integerGrams directData pair0521 1505 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair1505
    1505 pair_query1505.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair1505
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair1505
      8 21 28 35 0
      0 0 0 0
      pair_query0521.permutations pair_query1505.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair1505
        521 1505 2 1 5 15 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query1505
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 35 21
        34 1 5 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 28 21
        32 1 5 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 35 8
        32 1 35 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1435 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 28 8
        34 1 25 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1442 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1015 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0521_1544 :
    rowColumnCheck integerGrams directData pair0521 1544 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair1544
    1544 pair_query1544.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair1544
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair1544
      8 21 29 36 0
      0 0 0 0
      pair_query0521.permutations pair_query1544.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair1544
        521 1544 2 1 5 16 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query1544
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 29 36 21
        38 2 8 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0565 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 36 29 21
        36 2 8 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0572 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 36 8
        36 2 26 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1436 ordered_query2420
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 29 8
        38 2 22 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1443 ordered_query1951
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0521_1820 :
    rowColumnCheck integerGrams directData pair0521 1820 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair1820
    1820 pair_query1820.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair1820
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair1820
      8 21 37 44 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0521.permutations pair_query1820.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair1820
        521 1820 2 1 5 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query1820
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 37 44 21
        69 2 1 14 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0573 ordered_query2969
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 44 37 21
        71 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0580 ordered_query2500
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 37 44 8
        71 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1444 ordered_query2956
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 44 37 8
        69 2 5 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1451 ordered_query2487
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0150 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0521_2026 :
    rowColumnCheck integerGrams directData pair0521 2026 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair2026
    2026 pair_query2026.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair2026
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair2026
      8 21 45 46 0
      0 0 0 0
      pair_query0521.permutations pair_query2026.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair2026
        521 2026 2 1 5 17 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query2026
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 45 46 21
        103 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0581 ordered_query3103
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 46 45 21
        101 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0582 ordered_query3036
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 45 46 8
        101 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1452 ordered_query3090
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 46 45 8
        103 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1453 ordered_query3023
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0521_2075 :
    rowColumnCheck integerGrams directData pair0521 2075 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair2075
    2075 pair_query2075.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair2075
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair2075
      8 21 47 54 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0521.permutations pair_query2075.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair2075
        521 2075 2 1 5 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query2075
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 47 54 21
        85 2 1 14 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0583 ordered_query3639
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 54 47 21
        87 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0590 ordered_query3170
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 47 54 8
        87 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1454 ordered_query3626
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 54 47 8
        85 2 5 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1461 ordered_query3157
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0150 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0521_2201 :
    rowColumnCheck integerGrams directData pair0521 2201 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair2201
    2201 pair_query2201.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair2201
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair2201
      8 21 55 56 0
      0 0 0 0
      pair_query0521.permutations pair_query2201.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair2201
        521 2201 2 1 5 18 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query2201
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 55 56 21
        119 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0591 ordered_query3773
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 56 55 21
        117 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0592 ordered_query3706
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 55 56 8
        117 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1462 ordered_query3760
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 56 55 8
        119 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1463 ordered_query3693
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0521_2230 :
    rowColumnCheck integerGrams directData pair0521 2230 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair2230
    2230 pair_query2230.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair2230
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair2230
      8 21 57 64 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0521.permutations pair_query2230.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair2230
        521 2230 2 1 5 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query2230
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 57 64 21
        84 2 1 14 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0593 ordered_query4309
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 64 57 21
        86 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0600 ordered_query3840
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 57 64 8
        86 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1464 ordered_query4296
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 64 57 8
        84 2 5 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1471 ordered_query3827
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0150 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0521_2276 :
    rowColumnCheck integerGrams directData pair0521 2276 = true := by
  apply row_decoded_column integerGrams directData pair0521 pair2276
    2276 pair_query2276.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0521 pair2276
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0521 pair2276
      8 21 65 66 0
      0 0 0 0
      pair_query0521.permutations pair_query2276.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0521 pair2276
        521 2276 2 1 5 19 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0521 pair_query2276
        holo_map002 holo_dim1 holo_nums1
        entry_holo1_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 65 66 21
        118 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0601 ordered_query4443
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 66 65 21
        116 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0602 ordered_query4376
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 65 66 8
        116 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1472 ordered_query4430
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 66 65 8
        118 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1473 ordered_query4363
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0522_0020 :
    rowColumnCheck integerGrams directData pair0522 20 = true := by
  apply row_decoded_column integerGrams directData pair0522 pair0020
    20 pair_query0020.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair0020
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0522 pair0020
      8 22 0 20 0
      0 0 0 0
      pair_query0522.permutations pair_query0020.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0522 pair0020
        522 20 6 2 8 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0522 pair_query0020
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 20 22
        68 1 10 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0536 ordered_query1362
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0424 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 0 22
        66 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query0022
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 0 20 8
        66 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1474 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 20 0 8
        68 1 34 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1494 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1360 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0522_0274 :
    rowColumnCheck integerGrams directData pair0522 274 = true := by
  apply row_decoded_column integerGrams directData pair0522 pair0274
    274 pair_query0274.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair0274
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0522 pair0274
      8 22 4 16 0
      0 0 0 0
      pair_query0522.permutations pair_query0274.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0522 pair0274
        522 274 6 2 8 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0522 pair_query0274
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 16 22
        64 1 20 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0540 ordered_query1094
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0804 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 4 22
        70 2 1 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0552 ordered_query0290
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 4 16 8
        70 2 19 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1478 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 16 4 8
        64 1 14 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1490 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0590 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0522_0337 :
    rowColumnCheck integerGrams directData pair0522 337 = true := by
  apply row_decoded_column integerGrams directData pair0522 pair0337
    337 pair_query0337.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair0337
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0522 pair0337
      8 22 5 17 0
      0 0 0 0
      pair_query0522.permutations pair_query0337.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0522 pair0337
        522 337 6 2 8 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0522 pair_query0337
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 17 22
        72 2 20 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0541 ordered_query1161
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 17 5 22
        78 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0553 ordered_query0357
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 5 17 8
        78 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1479 ordered_query1147
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 17 5 8
        72 2 11 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1491 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0522_0399 :
    rowColumnCheck integerGrams directData pair0522 399 = true := by
  apply row_decoded_column integerGrams directData pair0522 pair0399
    399 pair_query0399.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair0399
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0522 pair0399
      8 22 6 18 0
      0 0 0 0
      pair_query0522.permutations pair_query0399.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0522 pair0399
        522 399 6 2 8 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0522 pair_query0399
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 18 22
        200 2 20 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0542 ordered_query1228
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 18 6 22
        206 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0554 ordered_query0424
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 6 18 8
        206 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1480 ordered_query1214
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 18 6 8
        200 2 11 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1492 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0522_0460 :
    rowColumnCheck integerGrams directData pair0522 460 = true := by
  apply row_decoded_column integerGrams directData pair0522 pair0460
    460 pair_query0460.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair0460
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0522 pair0460
      8 22 7 19 0
      0 0 0 0
      pair_query0522.permutations pair_query0460.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0522 pair0460
        522 460 6 2 8 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0522 pair_query0460
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 19 22
        192 2 20 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0543 ordered_query1295
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 19 7 22
        198 3 1 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0555 ordered_query0491
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 7 19 8
        198 3 13 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1481 ordered_query1281
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 19 7 8
        192 2 11 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1493 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0333 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0522_0522 :
    rowColumnCheck integerGrams directData pair0522 522 = true := by
  apply row_decoded_column integerGrams directData pair0522 pair0522
    522 pair_query0522.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair0522
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0522 pair0522
      8 22 8 22 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0522.permutations pair_query0522.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0522 pair0522
        522 522 6 2 8 8 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0522 pair_query0522
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 22 22
        0 0 8 22 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query1496
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 8 22
        6 2 8 8 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0558 ordered_query0558
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 8 22 8
        6 2 19 19 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1482 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 22 8 8
        0 0 22 8 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1496 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1482 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0522_0747 :
    rowColumnCheck integerGrams directData pair0522 747 = true := by
  apply row_decoded_column integerGrams directData pair0522 pair0747
    747 pair_query0747.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair0747
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0522 pair0747
      8 22 12 21 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0522.permutations pair_query0747.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0522 pair0747
        522 747 6 2 8 9 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0522 pair_query0747
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 21 22
        4 1 20 24 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0548 ordered_query1429
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0824 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 12 22
        2 1 5 6 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query0826
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 12 21 8
        2 1 16 15 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1486 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0655 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 21 12 8
        4 1 34 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1495 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1390 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0522_1299 :
    rowColumnCheck integerGrams directData pair0522 1299 = true := by
  apply row_decoded_column integerGrams directData pair0522 pair1299
    1299 pair_query1299.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair1299
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0522 pair1299
      8 22 23 34 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0522.permutations pair_query1299.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0522 pair1299
        522 1299 6 2 8 10 14
        1 1 (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0522 pair_query1299
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 23 34 22
        102 2 1 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0559 ordered_query2300
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 23 22
        96 2 8 20 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query1563
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 23 34 8
        96 2 25 19 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1497 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 34 23 8
        102 2 23 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1508 ordered_query1549
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0522_1461 :
    rowColumnCheck integerGrams directData pair0522 1461 = true := by
  apply row_decoded_column integerGrams directData pair0522 pair1461
    1461 pair_query1461.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair1461
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0522 pair1461
      8 22 27 30 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0522.permutations pair_query1461.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0522 pair1461
        522 1461 6 2 8 11 14
        1 1 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0522 pair_query1461
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 30 22
        98 2 8 24 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0563 ordered_query2032
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 30 27 22
        100 2 1 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0566 ordered_query1831
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 27 30 8
        100 2 27 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1501 ordered_query2018
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 30 27 8
        98 2 21 19 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1504 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_0522_1506 :
    rowColumnCheck integerGrams directData pair0522 1506 = true := by
  apply row_decoded_column integerGrams directData pair0522 pair1506
    1506 pair_query1506.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair1506
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0522 pair1506
      8 22 28 36 0
      0 0 0 0
      pair_query0522.permutations pair_query1506.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0522 pair1506
        522 1506 6 2 8 12 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0522 pair_query1506
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 36 22
        34 1 5 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query2434
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 36 28 22
        36 2 8 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0572 ordered_query1898
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 28 36 8
        36 2 27 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1502 ordered_query2420
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 36 28 8
        34 1 26 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1510 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1055 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0522_1543 :
    rowColumnCheck integerGrams directData pair0522 1543 = true := by
  apply row_decoded_column integerGrams directData pair0522 pair1543
    1543 pair_query1543.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair1543
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0522 pair1543
      8 22 29 35 0
      0 0 0 0
      pair_query0522.permutations pair_query1543.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0522 pair1543
        522 1543 6 2 8 13 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0522 pair_query1543
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 29 35 22
        38 2 8 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0565 ordered_query2367
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 29 22
        32 1 5 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query1965
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 29 35 8
        32 1 36 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1503 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1455 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 35 29 8
        38 2 23 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1509 ordered_query1951
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0522_1930 :
    rowColumnCheck integerGrams directData pair0522 1930 = true := by
  apply row_decoded_column integerGrams directData pair0522 pair1930
    1930 pair_query1930.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair1930
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0522 pair1930
      8 22 41 44 0
      0 0 0 0
      pair_query0522.permutations pair_query1930.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0522 pair1930
        522 1930 6 2 8 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0522 pair_query1930
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 41 44 22
        65 2 8 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0577 ordered_query2970
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 44 41 22
        71 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0580 ordered_query2769
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 41 44 8
        71 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1515 ordered_query2956
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 44 41 8
        65 2 5 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1518 ordered_query2755
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0522_2145 :
    rowColumnCheck integerGrams directData pair0522 2145 = true := by
  apply row_decoded_column integerGrams directData pair0522 pair2145
    2145 pair_query2145.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair2145
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0522 pair2145
      8 22 51 54 0
      0 0 0 0
      pair_query0522.permutations pair_query2145.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0522 pair2145
        522 2145 6 2 8 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0522 pair_query2145
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 51 54 22
        81 2 8 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0587 ordered_query3640
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 54 51 22
        87 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0590 ordered_query3439
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 51 54 8
        87 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1525 ordered_query3626
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 54 51 8
        81 2 5 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1528 ordered_query3425
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0522_2260 :
    rowColumnCheck integerGrams directData pair0522 2260 = true := by
  apply row_decoded_column integerGrams directData pair0522 pair2260
    2260 pair_query2260.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0522 pair2260
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0522 pair2260
      8 22 61 64 0
      0 0 0 0
      pair_query0522.permutations pair_query2260.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0522 pair2260
        522 2260 6 2 8 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0522 pair_query2260
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 61 64 22
        80 2 8 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0597 ordered_query4310
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 64 61 22
        86 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0600 ordered_query4109
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 61 64 8
        86 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1535 ordered_query4296
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 64 61 8
        80 2 5 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1538 ordered_query4095
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0523_0028 :
    rowColumnCheck integerGrams directData pair0523 28 = true := by
  apply row_decoded_column integerGrams directData pair0523 pair0028
    28 pair_query0028.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair0028
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0523 pair0028
      8 23 0 28 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query0523.permutations pair_query0028.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0523 pair0028
        523 28 102 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query0523 pair_query0028
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 28 23
        68 1 10 15 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query0536 ordered_query1899
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 0 23
        34 1 5 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query0564 ordered_query0023
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0200 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 0 28 8
        34 1 10 15 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query1541 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 28 0 8
        68 1 5 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query1569 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0200 (by decide +kernel))
  · exact scalar030_05

theorem coefficient_0523_0287 :
    rowColumnCheck integerGrams directData pair0523 287 = true := by
  apply row_decoded_column integerGrams directData pair0523 pair0287
    287 pair_query0287.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair0287
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0523 pair0287
      8 23 4 29 0
      0 0 0 0
      pair_query0523.permutations pair_query0287.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0523 pair0287
        523 287 102 2 1 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0523 pair_query0287
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 29 23
        64 1 20 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0540 ordered_query1966
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0815 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 29 4 23
        38 2 8 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0565 ordered_query0291
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 4 29 8
        38 2 10 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1545 ordered_query1951
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 29 4 8
        64 1 5 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1570 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0230 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0523_0523 :
    rowColumnCheck integerGrams directData pair0523 523 = true := by
  apply row_decoded_column integerGrams directData pair0523 pair0523
    523 pair_query0523.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair0523
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0523 pair0523
      8 23 8 23 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query0523.permutations pair_query0523.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0523 pair0523
        523 523 102 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query0523 pair_query0523
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 23 23
        0 0 8 23 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0544 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 23 8 23
        102 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0559 ordered_query0559
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 8 23 8
        102 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query1549 ordered_query1549
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 8 8
        0 0 23 8 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query1564 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1549 (by decide +kernel))
  · exact scalar030_07

theorem coefficient_0523_0582 :
    rowColumnCheck integerGrams directData pair0523 582 = true := by
  apply row_decoded_column integerGrams directData pair0523 pair0582
    582 pair_query0582.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair0582
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0523 pair0582
      8 23 9 24 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0523.permutations pair_query0582.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0523 pair0582
        523 582 102 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0523 pair_query0582
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 24 23
        8 1 2 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query1631
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 24 9 23
        110 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0560 ordered_query0626
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 9 24 8
        110 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1550 ordered_query1616
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 24 9 8
        8 1 5 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1565 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0212 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0523_0640 :
    rowColumnCheck integerGrams directData pair0523 640 = true := by
  apply row_decoded_column integerGrams directData pair0523 pair0640
    640 pair_query0640.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair0640
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0523 pair0640
      8 23 10 25 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0523.permutations pair_query0640.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0523 pair0640
        523 640 102 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0523 pair_query0640
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 25 23
        136 1 2 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query1698
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 25 10 23
        238 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0561 ordered_query0693
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 10 25 8
        238 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1551 ordered_query1683
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 25 10 8
        136 1 5 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1566 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0212 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0523_0697 :
    rowColumnCheck integerGrams directData pair0523 697 = true := by
  apply row_decoded_column integerGrams directData pair0523 pair0697
    697 pair_query0697.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair0697
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0523 pair0697
      8 23 11 26 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0523.permutations pair_query0697.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0523 pair0697
        523 697 102 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0523 pair_query0697
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 26 23
        128 1 2 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query1765
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 26 11 23
        230 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0562 ordered_query0760
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 11 26 8
        230 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1552 ordered_query1750
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 26 11 8
        128 1 5 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1567 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0212 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0523_0753 :
    rowColumnCheck integerGrams directData pair0523 753 = true := by
  apply row_decoded_column integerGrams directData pair0523 pair0753
    753 pair_query0753.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair0753
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0523 pair0753
      8 23 12 27 0
      0 0 0 0
      pair_query0523.permutations pair_query0753.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0523 pair0753
        523 753 102 2 1 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0523 pair_query0753
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 27 23
        4 1 20 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0548 ordered_query1832
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0815 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 12 23
        98 2 8 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query0827
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 12 27 8
        98 2 10 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1553 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 27 12 8
        4 1 5 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1568 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0230 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0523_0971 :
    rowColumnCheck integerGrams directData pair0523 971 = true := by
  apply row_decoded_column integerGrams directData pair0523 pair0971
    971 pair_query0971.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair0971
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0523 pair0971
      8 23 16 35 0
      0 0 0 0
      pair_query0523.permutations pair_query0971.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0523 pair0971
        523 971 102 2 1 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0523 pair_query0971
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 35 23
        70 2 1 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0552 ordered_query2368
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 16 23
        32 1 5 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 35 8
        32 1 20 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1557 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0815 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 35 16 8
        70 2 20 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1576 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0523_1166 :
    rowColumnCheck integerGrams directData pair0523 1166 = true := by
  apply row_decoded_column integerGrams directData pair0523 pair1166
    1166 pair_query1166.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair1166
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0523 pair1166
      8 23 20 36 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0523.permutations pair_query1166.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0523 pair1166
        523 1166 102 2 1 12 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0523 pair_query1166
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 36 23
        66 2 8 25 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0556 ordered_query2435
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 36 20 23
        36 2 8 25 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0572 ordered_query1363
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 20 36 8
        36 2 20 19 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1561 ordered_query2420
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 36 20 8
        66 2 20 19 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1577 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0523_1206 :
    rowColumnCheck integerGrams directData pair0523 1206 = true := by
  apply row_decoded_column integerGrams directData pair0523 pair1206
    1206 pair_query1206.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair1206
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0523 pair1206
      8 23 21 30 0
      0 0 0 0
      pair_query0523.permutations pair_query1206.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0523 pair1206
        523 1206 102 2 1 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0523 pair_query1206
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 30 23
        2 1 5 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 30 21 23
        100 2 1 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0566 ordered_query1430
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 21 30 8
        100 2 20 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1562 ordered_query2018
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 21 8
        2 1 20 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1571 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0815 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0523_1255 :
    rowColumnCheck integerGrams directData pair0523 1255 = true := by
  apply row_decoded_column integerGrams directData pair0523 pair1255
    1255 pair_query1255.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair1255
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0523 pair1255
      8 23 22 34 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0523.permutations pair_query1255.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0523 pair1255
        523 1255 102 2 1 13 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0523 pair_query1255
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 34 23
        6 2 8 25 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0558 ordered_query2301
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 22 23
        96 2 8 25 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query1497
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 22 34 8
        96 2 20 19 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1563 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 34 22 8
        6 2 20 19 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1575 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0523_1956 :
    rowColumnCheck integerGrams directData pair0523 1956 = true := by
  apply row_decoded_column integerGrams directData pair0523 pair1956
    1956 pair_query1956.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair1956
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0523 pair1956
      8 23 42 45 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0523.permutations pair_query1956.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0523 pair1956
        523 1956 102 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0523 pair_query1956
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 42 45 23
        1 1 5 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0578 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 45 42 23
        103 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0581 ordered_query2837
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 42 45 8
        103 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1583 ordered_query3023
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 42 8
        1 1 8 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query2822
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0335 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0523_2161 :
    rowColumnCheck integerGrams directData pair0523 2161 = true := by
  apply row_decoded_column integerGrams directData pair0523 pair2161
    2161 pair_query2161.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair2161
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0523 pair2161
      8 23 52 55 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0523.permutations pair_query2161.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0523 pair2161
        523 2161 102 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0523 pair_query2161
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 52 55 23
        17 1 5 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0588 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 55 52 23
        119 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0591 ordered_query3507
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 52 55 8
        119 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1593 ordered_query3693
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 52 8
        17 1 8 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query3492
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0335 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0523_2266 :
    rowColumnCheck integerGrams directData pair0523 2266 = true := by
  apply row_decoded_column integerGrams directData pair0523 pair2266
    2266 pair_query2266.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0523 pair2266
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0523 pair2266
      8 23 62 65 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0523.permutations pair_query2266.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0523 pair2266
        523 2266 102 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0523 pair_query2266
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 62 65 23
        16 1 5 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0598 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 65 62 23
        118 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0601 ordered_query4177
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 62 65 8
        118 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1603 ordered_query4363
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 62 8
        16 1 8 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query4162
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0335 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0524_0094 :
    rowColumnCheck integerGrams directData pair0524 94 = true := by
  apply row_decoded_column integerGrams directData pair0524 pair0094
    94 pair_query0094.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0524 pair0094
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0524 pair0094
      8 24 1 28 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0524.permutations pair_query0094.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0524 pair0094
        524 94 110 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0524 pair_query0094
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 28 24
        76 2 10 12 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0537 ordered_query1900
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 1 24
        34 1 5 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query0091
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0201 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 1 28 8
        34 1 11 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1609 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0455 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 28 1 8
        76 2 3 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1636 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0085 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0524_0349 :
    rowColumnCheck integerGrams directData pair0524 349 = true := by
  apply row_decoded_column integerGrams directData pair0524 pair0349
    349 pair_query0349.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0524 pair0349
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0524 pair0349
      8 24 5 29 0
      0 0 0 0
      pair_query0524.permutations pair_query0349.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0524 pair0349
        524 349 110 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0524 pair_query0349
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 29 24
        72 2 20 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0541 ordered_query1967
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 29 5 24
        38 2 8 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0565 ordered_query0359
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 5 29 8
        38 2 11 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1613 ordered_query1951
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 29 5 8
        72 2 3 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1637 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0109 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0524_0524 :
    rowColumnCheck integerGrams directData pair0524 524 = true := by
  apply row_decoded_column integerGrams directData pair0524 pair0524
    524 pair_query0524.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0524 pair0524
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0524 pair0524
      8 24 8 24 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0524.permutations pair_query0524.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0524 pair0524
        524 524 110 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0524 pair_query0524
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 24 24
        0 0 8 24 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query1632
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0560 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 24 8 24
        110 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0560 ordered_query0560
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 8 24 8
        110 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1616 ordered_query1616
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 24 8 8
        0 0 24 8 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1632 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1616 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0524_0581 :
    rowColumnCheck integerGrams directData pair0524 581 = true := by
  apply row_decoded_column integerGrams directData pair0524 pair0581
    581 pair_query0581.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0524 pair0581
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0524 pair0581
      8 24 9 23 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0524.permutations pair_query0581.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0524 pair0581
        524 581 110 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0524 pair_query0581
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 23 24
        8 1 2 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query1565
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 23 9 24
        102 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0559 ordered_query0627
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 9 23 8
        102 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1617 ordered_query1549
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 23 9 8
        8 1 15 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1631 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0612 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0524_0641 :
    rowColumnCheck integerGrams directData pair0524 641 = true := by
  apply row_decoded_column integerGrams directData pair0524 pair0641
    641 pair_query0641.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0524 pair0641
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0524 pair0641
      8 24 10 26 0
      0 0 0 0
      pair_query0524.permutations pair_query0641.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0524 pair0641
        524 641 110 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0524 pair_query0641
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 26 24
        136 1 2 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query1766
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 26 10 24
        230 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0562 ordered_query0694
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 10 26 8
        230 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1618 ordered_query1750
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 26 10 8
        136 1 25 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1634 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1012 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0524_0696 :
    rowColumnCheck integerGrams directData pair0524 696 = true := by
  apply row_decoded_column integerGrams directData pair0524 pair0696
    696 pair_query0696.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0524 pair0696
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0524 pair0696
      8 24 11 25 0
      0 0 0 0
      pair_query0524.permutations pair_query0696.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0524 pair0696
        524 696 110 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0524 pair_query0696
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 25 24
        128 1 2 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query1699
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 25 11 24
        238 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0561 ordered_query0761
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 11 25 8
        238 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1619 ordered_query1683
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 25 11 8
        128 1 35 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1633 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1412 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0524_0807 :
    rowColumnCheck integerGrams directData pair0524 807 = true := by
  apply row_decoded_column integerGrams directData pair0524 pair0807
    807 pair_query0807.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0524 pair0807
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0524 pair0807
      8 24 13 27 0
      0 0 0 0
      pair_query0524.permutations pair_query0807.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0524 pair0807
        524 807 110 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0524 pair_query0807
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 27 24
        12 2 20 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0549 ordered_query1833
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 13 24
        98 2 8 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query0895
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 13 27 8
        98 2 11 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1621 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 27 13 8
        12 2 3 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1635 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0109 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0524_1021 :
    rowColumnCheck integerGrams directData pair0524 1021 = true := by
  apply row_decoded_column integerGrams directData pair0524 pair1021
    1021 pair_query1021.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0524 pair1021
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0524 pair1021
      8 24 17 35 0
      0 0 0 0
      pair_query0524.permutations pair_query1021.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0524 pair1021
        524 1021 110 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0524 pair_query1021
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 17 35 24
        78 3 1 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0553 ordered_query2369
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 17 24
        32 1 5 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query1163
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 17 35 8
        32 1 21 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1625 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0855 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 35 17 8
        78 3 14 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1643 ordered_query1147
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0524_1207 :
    rowColumnCheck integerGrams directData pair0524 1207 = true := by
  apply row_decoded_column integerGrams directData pair0524 pair1207
    1207 pair_query1207.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0524 pair1207
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0524 pair1207
      8 24 21 31 0
      0 0 0 0
      pair_query0524.permutations pair_query1207.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0524 pair1207
        524 1207 110 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0524 pair_query1207
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 31 24
        2 1 5 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query2101
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 31 21 24
        108 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0567 ordered_query1431
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 21 31 8
        108 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1629 ordered_query2085
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 31 21 8
        2 1 21 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1639 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0855 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0525_0159 :
    rowColumnCheck integerGrams directData pair0525 159 = true := by
  apply row_decoded_column integerGrams directData pair0525 pair0159
    159 pair_query0159.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0525 pair0159
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0525 pair0159
      8 25 2 28 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0525.permutations pair_query0159.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0525 pair0159
        525 159 238 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0525 pair_query0159
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 28 25
        204 2 10 12 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0538 ordered_query1901
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 2 25
        34 1 5 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query0159
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0202 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 2 28 8
        34 1 12 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1677 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 28 2 8
        204 2 3 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1703 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0085 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0525_0410 :
    rowColumnCheck integerGrams directData pair0525 410 = true := by
  apply row_decoded_column integerGrams directData pair0525 pair0410
    410 pair_query0410.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0525 pair0410
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0525 pair0410
      8 25 6 29 0
      0 0 0 0
      pair_query0525.permutations pair_query0410.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0525 pair0410
        525 410 238 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0525 pair_query0410
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 29 25
        200 2 20 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0542 ordered_query1968
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 29 6 25
        38 2 8 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0565 ordered_query0427
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 6 29 8
        38 2 12 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1681 ordered_query1951
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 29 6 8
        200 2 3 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1704 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0109 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0525_0525 :
    rowColumnCheck integerGrams directData pair0525 525 = true := by
  apply row_decoded_column integerGrams directData pair0525 pair0525
    525 pair_query0525.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0525 pair0525
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0525 pair0525
      8 25 8 25 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0525.permutations pair_query0525.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0525 pair0525
        525 525 238 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0525 pair_query0525
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 25 25
        0 0 8 25 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query1700
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0561 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 25 8 25
        238 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0561 ordered_query0561
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 8 25 8
        238 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1683 ordered_query1683
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 25 8 8
        0 0 25 8 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1700 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1683 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0525_0584 :
    rowColumnCheck integerGrams directData pair0525 584 = true := by
  apply row_decoded_column integerGrams directData pair0525 pair0584
    584 pair_query0584.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0525 pair0584
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0525 pair0584
      8 25 9 26 0
      0 0 0 0
      pair_query0525.permutations pair_query0584.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0525 pair0584
        525 584 238 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0525 pair_query0584
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 26 25
        8 1 2 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query1767
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 26 9 25
        230 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0562 ordered_query0628
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 9 26 8
        230 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1684 ordered_query1750
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 26 9 8
        8 1 25 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1701 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1012 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0525_0638 :
    rowColumnCheck integerGrams directData pair0525 638 = true := by
  apply row_decoded_column integerGrams directData pair0525 pair0638
    638 pair_query0638.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0525 pair0638
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0525 pair0638
      8 25 10 23 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0525.permutations pair_query0638.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0525 pair0638
        525 638 238 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0525 pair_query0638
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 23 25
        136 1 2 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query1566
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 23 10 25
        102 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0559 ordered_query0695
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 10 23 8
        102 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1685 ordered_query1549
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 23 10 8
        136 1 15 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1698 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0612 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0525_0695 :
    rowColumnCheck integerGrams directData pair0525 695 = true := by
  apply row_decoded_column integerGrams directData pair0525 pair0695
    695 pair_query0695.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0525 pair0695
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0525 pair0695
      8 25 11 24 0
      0 0 0 0
      pair_query0525.permutations pair_query0695.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0525 pair0695
        525 695 238 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0525 pair_query0695
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 24 25
        128 1 2 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query1633
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 24 11 25
        110 3 1 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0560 ordered_query0762
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 11 24 8
        110 3 9 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1686 ordered_query1616
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 24 11 8
        128 1 25 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1699 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1012 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0525_0860 :
    rowColumnCheck integerGrams directData pair0525 860 = true := by
  apply row_decoded_column integerGrams directData pair0525 pair0860
    860 pair_query0860.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0525 pair0860
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0525 pair0860
      8 25 14 27 0
      0 0 0 0
      pair_query0525.permutations pair_query0860.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0525 pair0860
        525 860 238 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0525 pair_query0860
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 27 25
        140 2 20 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0550 ordered_query1834
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 14 25
        98 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query0963
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 14 27 8
        98 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1689 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 27 14 8
        140 2 3 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1702 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0109 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0525_1070 :
    rowColumnCheck integerGrams directData pair0525 1070 = true := by
  apply row_decoded_column integerGrams directData pair0525 pair1070
    1070 pair_query1070.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0525 pair1070
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0525 pair1070
      8 25 18 35 0
      0 0 0 0
      pair_query0525.permutations pair_query1070.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0525 pair1070
        525 1070 238 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0525 pair_query1070
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 18 35 25
        206 3 1 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0554 ordered_query2370
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 18 25
        32 1 5 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query1231
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 18 35 8
        32 1 22 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1693 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0895 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 35 18 8
        206 3 14 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1710 ordered_query1214
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0525_1208 :
    rowColumnCheck integerGrams directData pair0525 1208 = true := by
  apply row_decoded_column integerGrams directData pair0525 pair1208
    1208 pair_query1208.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0525 pair1208
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0525 pair1208
      8 25 21 32 0
      0 0 0 0
      pair_query0525.permutations pair_query1208.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0525 pair1208
        525 1208 238 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0525 pair_query1208
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 32 25
        2 1 5 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query2169
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 32 21 25
        236 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0568 ordered_query1432
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 21 32 8
        236 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1696 ordered_query2152
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 32 21 8
        2 1 22 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1707 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0895 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0526_0223 :
    rowColumnCheck integerGrams directData pair0526 223 = true := by
  apply row_decoded_column integerGrams directData pair0526 pair0223
    223 pair_query0223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0526 pair0223
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0526 pair0223
      8 26 3 28 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0526.permutations pair_query0223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0526 pair0223
        526 223 230 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0526 pair_query0223
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 28 26
        196 2 10 12 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0539 ordered_query1902
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 3 26
        34 1 5 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query0227
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 3 28 8
        34 1 13 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1745 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 28 3 8
        196 2 3 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1770 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0085 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0526_0470 :
    rowColumnCheck integerGrams directData pair0526 470 = true := by
  apply row_decoded_column integerGrams directData pair0526 pair0470
    470 pair_query0470.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0526 pair0470
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0526 pair0470
      8 26 7 29 0
      0 0 0 0
      pair_query0526.permutations pair_query0470.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0526 pair0470
        526 470 230 3 1 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0526 pair_query0470
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 29 26
        192 2 20 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0543 ordered_query1969
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 29 7 26
        38 2 8 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0565 ordered_query0495
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 7 29 8
        38 2 13 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1749 ordered_query1951
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 29 7 8
        192 2 3 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1771 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0109 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0526_0526 :
    rowColumnCheck integerGrams directData pair0526 526 = true := by
  apply row_decoded_column integerGrams directData pair0526 pair0526
    526 pair_query0526.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0526 pair0526
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0526 pair0526
      8 26 8 26 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0526.permutations pair_query0526.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0526 pair0526
        526 526 230 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0526 pair_query0526
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 26 26
        0 0 8 26 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query1768
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0562 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 26 8 26
        230 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0562 ordered_query0562
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 8 26 8
        230 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1750 ordered_query1750
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 26 8 8
        0 0 26 8 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1768 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1750 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0526_0583 :
    rowColumnCheck integerGrams directData pair0526 583 = true := by
  apply row_decoded_column integerGrams directData pair0526 pair0583
    583 pair_query0583.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0526 pair0583
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0526 pair0583
      8 26 9 25 0
      0 0 0 0
      pair_query0526.permutations pair_query0583.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0526 pair0583
        526 583 230 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0526 pair_query0583
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 25 26
        8 1 2 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query1701
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 25 9 26
        238 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0561 ordered_query0629
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 9 25 8
        238 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1751 ordered_query1683
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 25 9 8
        8 1 35 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1767 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1412 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0526_0639 :
    rowColumnCheck integerGrams directData pair0526 639 = true := by
  apply row_decoded_column integerGrams directData pair0526 pair0639
    639 pair_query0639.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0526 pair0639
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0526 pair0639
      8 26 10 24 0
      0 0 0 0
      pair_query0526.permutations pair_query0639.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0526 pair0639
        526 639 230 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0526 pair_query0639
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 24 26
        136 1 2 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query1634
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 24 10 26
        110 3 1 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0560 ordered_query0696
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 10 24 8
        110 3 10 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1752 ordered_query1616
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 24 10 8
        136 1 35 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1766 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1412 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0526_0694 :
    rowColumnCheck integerGrams directData pair0526 694 = true := by
  apply row_decoded_column integerGrams directData pair0526 pair0694
    694 pair_query0694.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0526 pair0694
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0526 pair0694
      8 26 11 23 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0526.permutations pair_query0694.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0526 pair0694
        526 694 230 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0526 pair_query0694
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 23 26
        128 1 2 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query1567
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 23 11 26
        102 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0559 ordered_query0763
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 11 23 8
        102 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1753 ordered_query1549
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 23 11 8
        128 1 15 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1765 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0612 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0526_0912 :
    rowColumnCheck integerGrams directData pair0526 912 = true := by
  apply row_decoded_column integerGrams directData pair0526 pair0912
    912 pair_query0912.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0526 pair0912
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0526 pair0912
      8 26 15 27 0
      0 0 0 0
      pair_query0526.permutations pair_query0912.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0526 pair0912
        526 912 230 3 1 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0526 pair_query0912
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 27 26
        132 2 20 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0551 ordered_query1835
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 15 26
        98 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query1031
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 15 27 8
        98 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1757 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 27 15 8
        132 2 3 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1769 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0109 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0526_1118 :
    rowColumnCheck integerGrams directData pair0526 1118 = true := by
  apply row_decoded_column integerGrams directData pair0526 pair1118
    1118 pair_query1118.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0526 pair1118
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0526 pair1118
      8 26 19 35 0
      0 0 0 0
      pair_query0526.permutations pair_query1118.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0526 pair1118
        526 1118 230 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0526 pair_query1118
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 19 35 26
        198 3 1 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0555 ordered_query2371
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 19 26
        32 1 5 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query1299
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 19 35 8
        32 1 23 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1761 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0935 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 35 19 8
        198 3 14 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1777 ordered_query1281
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0526_1209 :
    rowColumnCheck integerGrams directData pair0526 1209 = true := by
  apply row_decoded_column integerGrams directData pair0526 pair1209
    1209 pair_query1209.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0526 pair1209
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0526 pair1209
      8 26 21 33 0
      0 0 0 0
      pair_query0526.permutations pair_query1209.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0526 pair1209
        526 1209 230 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0526 pair_query1209
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 33 26
        2 1 5 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query2237
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 33 21 26
        228 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0569 ordered_query1433
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 21 33 8
        228 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1763 ordered_query2219
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 33 21 8
        2 1 23 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1775 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0935 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0527_0029 :
    rowColumnCheck integerGrams directData pair0527 29 = true := by
  apply row_decoded_column integerGrams directData pair0527 pair0029
    29 pair_query0029.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair0029
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0527 pair0029
      8 27 0 29 0
      0 0 0 0
      pair_query0527.permutations pair_query0029.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0527 pair0029
        527 29 98 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0527 pair_query0029
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 29 27
        68 1 10 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0536 ordered_query1970
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 29 0 27
        38 2 8 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0565 ordered_query0027
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 0 29 8
        38 2 17 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1809 ordered_query1951
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 29 0 8
        68 1 25 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1838 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1000 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0527_0286 :
    rowColumnCheck integerGrams directData pair0527 286 = true := by
  apply row_decoded_column integerGrams directData pair0527 pair0286
    286 pair_query0286.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair0286
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0527 pair0286
      8 27 4 28 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0527.permutations pair_query0286.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0527 pair0286
        527 286 98 2 8 9 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0527 pair_query0286
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 28 27
        64 1 20 25 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0540 ordered_query1903
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0825 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 4 27
        34 1 5 4 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query0295
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 4 28 8
        34 1 14 15 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1813 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 28 4 8
        64 1 35 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1837 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1430 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0527_0527 :
    rowColumnCheck integerGrams directData pair0527 527 = true := by
  apply row_decoded_column integerGrams directData pair0527 pair0527
    527 pair_query0527.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair0527
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0527 pair0527
      8 27 8 27 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0527.permutations pair_query0527.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0527 pair0527
        527 527 98 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0527 pair_query0527
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 27 27
        0 0 8 27 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query1836
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 8 27
        98 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0563 ordered_query0563
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 8 27 8
        98 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1817 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 27 8 8
        0 0 27 8 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1836 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1817 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0527_0749 :
    rowColumnCheck integerGrams directData pair0527 749 = true := by
  apply row_decoded_column integerGrams directData pair0527 pair0749
    749 pair_query0749.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair0749
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0527 pair0749
      8 27 12 23 0
      0 0 0 0
      pair_query0527.permutations pair_query0749.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0527 pair0749
        527 749 98 2 8 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0527 pair_query0749
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 23 27
        4 1 20 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0548 ordered_query1568
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0805 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 23 12 27
        102 2 1 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0559 ordered_query0831
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 12 23 8
        102 2 18 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1821 ordered_query1549
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 23 12 8
        4 1 15 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1832 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0630 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0527_0804 :
    rowColumnCheck integerGrams directData pair0527 804 = true := by
  apply row_decoded_column integerGrams directData pair0527 pair0804
    804 pair_query0804.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair0804
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0527 pair0804
      8 27 13 24 0
      0 0 0 0
      pair_query0527.permutations pair_query0804.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0527 pair0804
        527 804 98 2 8 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0527 pair_query0804
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 24 27
        12 2 20 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0549 ordered_query1635
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 24 13 27
        110 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0560 ordered_query0898
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 13 24 8
        110 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1822 ordered_query1616
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 24 13 8
        12 2 12 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1833 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0527_0858 :
    rowColumnCheck integerGrams directData pair0527 858 = true := by
  apply row_decoded_column integerGrams directData pair0527 pair0858
    858 pair_query0858.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair0858
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0527 pair0858
      8 27 14 25 0
      0 0 0 0
      pair_query0527.permutations pair_query0858.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0527 pair0858
        527 858 98 2 8 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0527 pair_query0858
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 25 27
        140 2 20 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0550 ordered_query1702
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 25 14 27
        238 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0561 ordered_query0965
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 14 25 8
        238 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1823 ordered_query1683
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 25 14 8
        140 2 12 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1834 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0527_0911 :
    rowColumnCheck integerGrams directData pair0527 911 = true := by
  apply row_decoded_column integerGrams directData pair0527 pair0911
    911 pair_query0911.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair0911
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0527 pair0911
      8 27 15 26 0
      0 0 0 0
      pair_query0527.permutations pair_query0911.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0527 pair0911
        527 911 98 2 8 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0527 pair_query0911
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 26 27
        132 2 20 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0551 ordered_query1769
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 26 15 27
        230 3 1 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0562 ordered_query1032
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 15 26 8
        230 3 12 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1824 ordered_query1750
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 26 15 8
        132 2 12 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1835 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0527_0972 :
    rowColumnCheck integerGrams directData pair0527 972 = true := by
  apply row_decoded_column integerGrams directData pair0527 pair0972
    972 pair_query0972.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair0972
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0527 pair0972
      8 27 16 36 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0527.permutations pair_query0972.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0527 pair0972
        527 972 98 2 8 10 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0527 pair_query0972
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 36 27
        70 2 1 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0552 ordered_query2439
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 36 16 27
        36 2 8 24 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0572 ordered_query1099
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 16 36 8
        36 2 21 19 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1825 ordered_query2420
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 36 16 8
        70 2 22 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1845 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0527_1165 :
    rowColumnCheck integerGrams directData pair0527 1165 = true := by
  apply row_decoded_column integerGrams directData pair0527 pair1165
    1165 pair_query1165.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair1165
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0527 pair1165
      8 27 20 35 0
      0 0 0 0
      pair_query0527.permutations pair_query1165.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0527 pair1165
        527 1165 98 2 8 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0527 pair_query1165
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 35 27
        66 2 8 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query2372
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 20 27
        32 1 5 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query1367
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 20 35 8
        32 1 24 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1829 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0975 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 35 20 8
        66 2 23 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1844 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0527_1210 :
    rowColumnCheck integerGrams directData pair0527 1210 = true := by
  apply row_decoded_column integerGrams directData pair0527 pair1210
    1210 pair_query1210.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair1210
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0527 pair1210
      8 27 21 34 0
      0 0 0 0
      pair_query0527.permutations pair_query1210.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0527 pair1210
        527 1210 98 2 8 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0527 pair_query1210
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 34 27
        2 1 5 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query2305
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 21 27
        96 2 8 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query1434
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 21 34 8
        96 2 23 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1830 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 34 21 8
        2 1 24 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1843 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0975 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0527_1251 :
    rowColumnCheck integerGrams directData pair0527 1251 = true := by
  apply row_decoded_column integerGrams directData pair0527 pair1251
    1251 pair_query1251.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair1251
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0527 pair1251
      8 27 22 30 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0527.permutations pair_query1251.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0527 pair1251
        527 1251 98 2 8 11 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0527 pair_query1251
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 30 27
        6 2 8 24 28
        1 1 (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0558 ordered_query2037
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 30 22 27
        100 2 1 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0566 ordered_query1501
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 22 30 8
        100 2 22 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1831 ordered_query2018
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 30 22 8
        6 2 21 19 28
        1 1 (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1839 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_0527_1980 :
    rowColumnCheck integerGrams directData pair0527 1980 = true := by
  apply row_decoded_column integerGrams directData pair0527 pair1980
    1980 pair_query1980.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair1980
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0527 pair1980
      8 27 43 45 0
      0 0 0 0
      pair_query0527.permutations pair_query1980.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0527 pair1980
        527 1980 98 2 8 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0527 pair_query1980
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 43 45 27
        5 2 8 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0579 ordered_query3042
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 45 43 27
        103 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0581 ordered_query2908
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 43 45 8
        103 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1852 ordered_query3023
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 45 43 8
        5 2 6 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1854 ordered_query2889
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0527_2175 :
    rowColumnCheck integerGrams directData pair0527 2175 = true := by
  apply row_decoded_column integerGrams directData pair0527 pair2175
    2175 pair_query2175.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair2175
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0527 pair2175
      8 27 53 55 0
      0 0 0 0
      pair_query0527.permutations pair_query2175.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0527 pair2175
        527 2175 98 2 8 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0527 pair_query2175
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 53 55 27
        21 2 8 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0589 ordered_query3712
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 55 53 27
        119 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0591 ordered_query3578
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 53 55 8
        119 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1862 ordered_query3693
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 55 53 8
        21 2 6 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1864 ordered_query3559
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0527_2270 :
    rowColumnCheck integerGrams directData pair0527 2270 = true := by
  apply row_decoded_column integerGrams directData pair0527 pair2270
    2270 pair_query2270.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0527 pair2270
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0527 pair2270
      8 27 63 65 0
      0 0 0 0
      pair_query0527.permutations pair_query2270.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0527 pair2270
        527 2270 98 2 8 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0527 pair_query2270
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 65 27
        20 2 8 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0599 ordered_query4382
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 65 63 27
        118 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0601 ordered_query4248
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 63 65 8
        118 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1872 ordered_query4363
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 65 63 8
        20 2 6 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1874 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0528_0023 :
    rowColumnCheck integerGrams directData pair0528 23 = true := by
  apply row_decoded_column integerGrams directData pair0528 pair0023
    23 pair_query0023.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair0023
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0528 pair0023
      8 28 0 23 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0528.permutations pair_query0023.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0528 pair0023
        528 23 34 1 5 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0528 pair_query0023
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 23 28
        68 1 10 5 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0536 ordered_query1569
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0405 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 23 0 28
        102 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0559 ordered_query0028
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 0 23 8
        102 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query1876 ordered_query1549
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 23 0 8
        68 1 15 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query1899 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0600 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0528_0090 :
    rowColumnCheck integerGrams directData pair0528 90 = true := by
  apply row_decoded_column integerGrams directData pair0528 pair0090
    90 pair_query0090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair0090
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0528 pair0090
      8 28 1 24 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0528.permutations pair_query0090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0528 pair0090
        528 90 34 1 5 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0528 pair_query0090
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 24 28
        76 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0537 ordered_query1636
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 24 1 28
        110 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0560 ordered_query0095
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 1 24 8
        110 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1877 ordered_query1616
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 24 1 8
        76 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1900 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0528_0156 :
    rowColumnCheck integerGrams directData pair0528 156 = true := by
  apply row_decoded_column integerGrams directData pair0528 pair0156
    156 pair_query0156.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair0156
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0528 pair0156
      8 28 2 25 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0528.permutations pair_query0156.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0528 pair0156
        528 156 34 1 5 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0528 pair_query0156
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 25 28
        204 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0538 ordered_query1703
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 25 2 28
        238 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0561 ordered_query0162
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 2 25 8
        238 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1878 ordered_query1683
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 25 2 8
        204 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1901 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0528_0221 :
    rowColumnCheck integerGrams directData pair0528 221 = true := by
  apply row_decoded_column integerGrams directData pair0528 pair0221
    221 pair_query0221.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair0221
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0528 pair0221
      8 28 3 26 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0528.permutations pair_query0221.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0528 pair0221
        528 221 34 1 5 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0528 pair_query0221
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 26 28
        196 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0539 ordered_query1770
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 26 3 28
        230 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0562 ordered_query0229
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 3 26 8
        230 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1879 ordered_query1750
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 26 3 8
        196 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1902 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0528_0285 :
    rowColumnCheck integerGrams directData pair0528 285 = true := by
  apply row_decoded_column integerGrams directData pair0528 pair0285
    285 pair_query0285.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair0285
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0528 pair0285
      8 28 4 27 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0528.permutations pair_query0285.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0528 pair0285
        528 285 34 1 5 4 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0528 pair_query0285
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 27 28
        64 1 20 35 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0540 ordered_query1837
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0835 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 27 4 28
        98 2 8 9 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0563 ordered_query0296
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 4 27 8
        98 2 18 19 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query1880 ordered_query1817
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 27 4 8
        64 1 25 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1903 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1030 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0528_0528 :
    rowColumnCheck integerGrams directData pair0528 528 = true := by
  apply row_decoded_column integerGrams directData pair0528 pair0528
    528 pair_query0528.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair0528
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0528 pair0528
      8 28 8 28 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0528.permutations pair_query0528.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0528 pair0528
        528 528 34 1 5 5 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0528 pair_query0528
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 28 28
        0 0 8 28 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query1904
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 28 8 28
        34 1 5 5 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0564 ordered_query0564
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 8 28 8
        34 1 15 15 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query1884 ordered_query1884
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 28 8 8
        0 0 28 8 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query1904 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1884 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0528_0755 :
    rowColumnCheck integerGrams directData pair0528 755 = true := by
  apply row_decoded_column integerGrams directData pair0528 pair0755
    755 pair_query0755.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair0755
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0528 pair0755
      8 28 12 29 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0528.permutations pair_query0755.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0528 pair0755
        528 755 34 1 5 6 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0528 pair_query0755
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 29 28
        4 1 20 35 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0548 ordered_query1971
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0835 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 29 12 28
        38 2 8 9 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0565 ordered_query0832
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 12 29 8
        38 2 18 19 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query1888 ordered_query1951
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 29 12 8
        4 1 25 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1905 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1030 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0528_0966 :
    rowColumnCheck integerGrams directData pair0528 966 = true := by
  apply row_decoded_column integerGrams directData pair0528 pair0966
    966 pair_query0966.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair0966
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0528 pair0966
      8 28 16 30 0
      0 0 0 0
      pair_query0528.permutations pair_query0966.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0528 pair0966
        528 966 34 1 5 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0528 pair_query0966
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 16 30 28
        70 2 1 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0552 ordered_query2038
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 30 16 28
        100 2 1 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0566 ordered_query1100
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 16 30 8
        100 2 21 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1892 ordered_query2018
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 30 16 8
        70 2 21 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1906 ordered_query1080
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0528_1017 :
    rowColumnCheck integerGrams directData pair0528 1017 = true := by
  apply row_decoded_column integerGrams directData pair0528 pair1017
    1017 pair_query1017.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair1017
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0528 pair1017
      8 28 17 31 0
      0 0 0 0
      pair_query0528.permutations pair_query1017.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0528 pair1017
        528 1017 34 1 5 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0528 pair_query1017
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 17 31 28
        78 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0553 ordered_query2105
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 31 17 28
        108 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0567 ordered_query1167
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 17 31 8
        108 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1893 ordered_query2085
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 31 17 8
        78 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1907 ordered_query1147
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0528_1067 :
    rowColumnCheck integerGrams directData pair0528 1067 = true := by
  apply row_decoded_column integerGrams directData pair0528 pair1067
    1067 pair_query1067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair1067
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0528 pair1067
      8 28 18 32 0
      0 0 0 0
      pair_query0528.permutations pair_query1067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0528 pair1067
        528 1067 34 1 5 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0528 pair_query1067
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 18 32 28
        206 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0554 ordered_query2172
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 32 18 28
        236 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0568 ordered_query1234
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 18 32 8
        236 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1894 ordered_query2152
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 32 18 8
        206 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1908 ordered_query1214
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0528_1116 :
    rowColumnCheck integerGrams directData pair0528 1116 = true := by
  apply row_decoded_column integerGrams directData pair0528 pair1116
    1116 pair_query1116.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair1116
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0528 pair1116
      8 28 19 33 0
      0 0 0 0
      pair_query0528.permutations pair_query1116.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0528 pair1116
        528 1116 34 1 5 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0528 pair_query1116
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 19 33 28
        198 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0555 ordered_query2239
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 33 19 28
        228 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0569 ordered_query1301
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 19 33 8
        228 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1895 ordered_query2219
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 33 19 8
        198 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1909 ordered_query1281
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0528_1164 :
    rowColumnCheck integerGrams directData pair0528 1164 = true := by
  apply row_decoded_column integerGrams directData pair0528 pair1164
    1164 pair_query1164.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair1164
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0528 pair1164
      8 28 20 34 0
      0 0 0 0
      pair_query0528.permutations pair_query1164.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0528 pair1164
        528 1164 34 1 5 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0528 pair_query1164
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 20 34 28
        66 2 8 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0556 ordered_query2306
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 34 20 28
        96 2 8 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0570 ordered_query1368
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 20 34 8
        96 2 22 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1896 ordered_query2286
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 34 20 8
        66 2 22 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1910 ordered_query1348
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0528_1211 :
    rowColumnCheck integerGrams directData pair0528 1211 = true := by
  apply row_decoded_column integerGrams directData pair0528 pair1211
    1211 pair_query1211.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair1211
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0528 pair1211
      8 28 21 35 0
      0 0 0 0
      pair_query0528.permutations pair_query1211.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0528 pair1211
        528 1211 34 1 5 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0528 pair_query1211
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 21 35 28
        2 1 5 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0557 ordered_query2373
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 35 21 28
        32 1 5 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0571 ordered_query1435
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 21 35 8
        32 1 25 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1897 ordered_query2353
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 35 21 8
        2 1 25 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1911 ordered_query1415
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1015 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0528_1257 :
    rowColumnCheck integerGrams directData pair0528 1257 = true := by
  apply row_decoded_column integerGrams directData pair0528 pair1257
    1257 pair_query1257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair1257
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0528 pair1257
      8 28 22 36 0
      0 0 0 0
      pair_query0528.permutations pair_query1257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0528 pair1257
        528 1257 34 1 5 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0528 pair_query1257
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 36 28
        6 2 8 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0558 ordered_query2440
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 36 22 28
        36 2 8 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0572 ordered_query1502
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 22 36 8
        36 2 22 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1898 ordered_query2420
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 36 22 8
        6 2 22 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1912 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0528_1821 :
    rowColumnCheck integerGrams directData pair0528 1821 = true := by
  apply row_decoded_column integerGrams directData pair0528 pair1821
    1821 pair_query1821.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0528 pair1821
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0528 pair1821
      8 28 37 45 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0528.permutations pair_query1821.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0528 pair1821
        528 1821 34 1 5 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0528 pair_query1821
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 37 45 28
        69 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0573 ordered_query3043
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 45 37 28
        103 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0581 ordered_query2507
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 37 45 8
        103 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1913 ordered_query3023
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 45 37 8
        69 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1921 ordered_query2487
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
