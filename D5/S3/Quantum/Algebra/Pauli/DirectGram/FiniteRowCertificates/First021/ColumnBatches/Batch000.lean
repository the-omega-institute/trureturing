/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First021/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First021/ColumnBatches/Batch000.coefficient_1197_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Entries021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Entries021Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Entries021Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.MapsAndSupport021
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Entries022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Entries027Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Entries028Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Entries043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Entries046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Entries051Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Pairs054Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.MapsAndSupport062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Ordered062Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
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

theorem coefficient_1197_0000 :
    rowColumnCheck integerGrams directData pair1197 0 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0000
      21 21 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query1197.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0000
        1197 0 0 0 21 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 0 21
        70 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query1407 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_1197_0067 :
    rowColumnCheck integerGrams directData pair1197 67 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0067
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0067
      21 21 1 1 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1197.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0067
        1197 67 0 0 21 1 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 1 1 21
        78 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1408 ordered_query0088
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1197_0133 :
    rowColumnCheck integerGrams directData pair1197 133 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0133
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0133
      21 21 2 2 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1197.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0133
        1197 133 0 0 21 2 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1409 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 2 2 21
        206 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1409 ordered_query0155
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1197_0198 :
    rowColumnCheck integerGrams directData pair1197 198 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0198
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0198
      21 21 3 3 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1197.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0198
        1197 198 0 0 21 3 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1410 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 3 3 21
        198 3 11 0 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1410 ordered_query0222
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0198 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1197_0262 :
    rowColumnCheck integerGrams directData pair1197 262 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0262
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0262
      21 21 4 4 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1197.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0262
        1197 262 0 0 21 4 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 4 4 21
        66 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1411 ordered_query0289
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1197_0325 :
    rowColumnCheck integerGrams directData pair1197 325 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0325
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0325
      21 21 5 5 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0325
        1197 325 0 0 21 5 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 5 5 21
        74 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1412 ordered_query0356
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_0387 :
    rowColumnCheck integerGrams directData pair1197 387 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0387
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0387
      21 21 6 6 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0387
        1197 387 0 0 21 6 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 6 6 21
        202 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1413 ordered_query0423
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_0448 :
    rowColumnCheck integerGrams directData pair1197 448 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0448
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0448
      21 21 7 7 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0448
        1197 448 0 0 21 7 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 7 7 21
        194 3 12 6 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1414 ordered_query0490
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_0508 :
    rowColumnCheck integerGrams directData pair1197 508 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0508
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0508
      21 21 8 8 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1197.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0508
        1197 508 0 0 21 8 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 8 21
        2 1 15 5 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1415 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0605 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1197_0567 :
    rowColumnCheck integerGrams directData pair1197 567 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0567
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0567
      21 21 9 9 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1197.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0567
        1197 567 0 0 21 9 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1416 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 9 9 21
        10 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1416 ordered_query0624
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1197_0625 :
    rowColumnCheck integerGrams directData pair1197 625 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0625
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0625
      21 21 10 10 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1197.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0625
        1197 625 0 0 21 10 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 10 10 21
        138 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1417 ordered_query0691
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1197_0682 :
    rowColumnCheck integerGrams directData pair1197 682 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0682
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0682
      21 21 11 11 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1197.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0682
        1197 682 0 0 21 11 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 11 11 21
        130 2 12 3 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1418 ordered_query0758
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0339 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1197_0738 :
    rowColumnCheck integerGrams directData pair1197 738 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0738
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0738
      21 21 12 12 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1197.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0738
        1197 738 0 0 21 12 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 12 12 21
        6 2 18 9 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1419 ordered_query0825
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1197_0793 :
    rowColumnCheck integerGrams directData pair1197 793 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0793
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0793
      21 21 13 13 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0793
        1197 793 0 0 21 13 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1420 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 13 13 21
        14 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1420 ordered_query0892
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_0847 :
    rowColumnCheck integerGrams directData pair1197 847 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0847
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0847
      21 21 14 14 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0847
        1197 847 0 0 21 14 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1421 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 14 14 21
        142 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1421 ordered_query0959
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_0900 :
    rowColumnCheck integerGrams directData pair1197 900 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0900
      21 21 15 15 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0900
        1197 900 0 0 21 15 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1422 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 15 15 21
        134 3 12 6 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1422 ordered_query1026
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0222 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_0952 :
    rowColumnCheck integerGrams directData pair1197 952 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair0952
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair0952
      21 21 16 16 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query1197.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair0952
        1197 952 0 0 21 16 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1423 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 16 21
        68 1 14 4 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query1423 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0564 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_1197_1003 :
    rowColumnCheck integerGrams directData pair1197 1003 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1003
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1003
      21 21 17 17 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1197.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1003
        1197 1003 0 0 21 17 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1424 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 17 17 21
        76 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1424 ordered_query1160
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1197_1053 :
    rowColumnCheck integerGrams directData pair1197 1053 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1053
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1053
      21 21 18 18 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1197.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1053
        1197 1053 0 0 21 18 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1425 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 18 18 21
        204 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1425 ordered_query1227
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1197_1102 :
    rowColumnCheck integerGrams directData pair1197 1102 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1102
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1102
      21 21 19 19 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1197.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1102
        1197 1102 0 0 21 19 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1426 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 19 19 21
        196 2 11 2 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1426 ordered_query1294
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0310 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1197_1150 :
    rowColumnCheck integerGrams directData pair1197 1150 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1150
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1150
      21 21 20 20 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1197.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1150
        1197 1150 0 0 21 20 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 20 21
        64 1 24 34 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1427 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0994 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1197_1197 :
    rowColumnCheck integerGrams directData pair1197 1197 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1197
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1197
      21 21 21 21 128695636848020381690104523970
      38362529847845864109895476030
      pair_query1197.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1197
        1197 1197 0 0 21 21 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1428 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 21 21
        0 0 21 21 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1428 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_1197_1243 :
    rowColumnCheck integerGrams directData pair1197 1243 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1243
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1243
      21 21 22 22 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1197.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1243
        1197 1243 0 0 21 22 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1429 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 22 21
        4 1 24 34 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1429 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0994 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1197_1288 :
    rowColumnCheck integerGrams directData pair1197 1288 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1288
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1288
      21 21 23 23 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1197.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1288
        1197 1288 0 0 21 23 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 23 21
        100 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1430 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1197_1332 :
    rowColumnCheck integerGrams directData pair1197 1332 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1332
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1332
      21 21 24 24 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1332
        1197 1332 0 0 21 24 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1431 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 24 24 21
        108 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1431 ordered_query1629
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_1375 :
    rowColumnCheck integerGrams directData pair1197 1375 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1375
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1375
      21 21 25 25 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1375
        1197 1375 0 0 21 25 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 25 25 21
        236 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1432 ordered_query1696
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_1417 :
    rowColumnCheck integerGrams directData pair1197 1417 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1417
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1417
      21 21 26 26 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1417
        1197 1417 0 0 21 26 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 26 26 21
        228 3 17 14 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1433 ordered_query1763
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0320 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_1458 :
    rowColumnCheck integerGrams directData pair1197 1458 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1458
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1458
      21 21 27 27 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1197.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1458
        1197 1458 0 0 21 27 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 27 27 21
        96 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1434 ordered_query1830
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1197_1498 :
    rowColumnCheck integerGrams directData pair1197 1498 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1498
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1498
      21 21 28 28 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1197.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1498
        1197 1498 0 0 21 28 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 28 21
        32 1 35 25 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1435 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1425 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_1197_1537 :
    rowColumnCheck integerGrams directData pair1197 1537 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1537
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1537
      21 21 29 29 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1197.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1537
        1197 1537 0 0 21 29 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 29 21
        36 2 26 23 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1436 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1197_1575 :
    rowColumnCheck integerGrams directData pair1197 1575 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1575
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1575
      21 21 30 30 4303256926187669454648550998
      19562195458936079945351449002
      pair_query1197.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1575
        1197 1575 0 0 21 30 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1437 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 30 21
        102 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query1437 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_1197_1612 :
    rowColumnCheck integerGrams directData pair1197 1612 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1612
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1612
      21 21 31 31 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1612
        1197 1612 0 0 21 31 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 31 31 21
        110 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1438 ordered_query2098
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_1648 :
    rowColumnCheck integerGrams directData pair1197 1648 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1648
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1648
      21 21 32 32 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1648
        1197 1648 0 0 21 32 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 32 32 21
        238 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1439 ordered_query2165
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_1683 :
    rowColumnCheck integerGrams directData pair1197 1683 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1683
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1683
      21 21 33 33 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1683
        1197 1683 0 0 21 33 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1440 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 33 33 21
        230 3 15 16 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1440 ordered_query2232
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0286 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_1717 :
    rowColumnCheck integerGrams directData pair1197 1717 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1717
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1717
      21 21 34 34 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1197.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1717
        1197 1717 0 0 21 34 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 34 34 21
        98 2 22 27 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1441 ordered_query2299
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1197_1750 :
    rowColumnCheck integerGrams directData pair1197 1750 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1750
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1750
      21 21 35 35 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query1197.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1750
        1197 1750 0 0 21 35 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 35 21
        34 1 25 35 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query1442 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1035 (by decide +kernel))
  · exact scalar065_08

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1197_1782 :
    rowColumnCheck integerGrams directData pair1197 1782 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1782
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1782
      21 21 36 36 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query1197.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1782
        1197 1782 0 0 21 36 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 36 21
        38 2 22 27 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query1443 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_1197_1813 :
    rowColumnCheck integerGrams directData pair1197 1813 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1813
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1813
      21 21 37 37 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1197.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1813
        1197 1813 0 0 21 37 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 37 37 21
        71 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1444 ordered_query2500
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1197_1843 :
    rowColumnCheck integerGrams directData pair1197 1843 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1843
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1843
      21 21 38 38 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1197.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1843
        1197 1843 0 0 21 38 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 38 38 21
        79 4 2 3 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1445 ordered_query2567
        mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0015 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1197_1872 :
    rowColumnCheck integerGrams directData pair1197 1872 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1872
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1872
      21 21 39 39 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1197.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1872
        1197 1872 0 0 21 39 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1446 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 39 39 21
        207 4 2 3 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1446 ordered_query2634
        mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0015 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1197_1900 :
    rowColumnCheck integerGrams directData pair1197 1900 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1900
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1900
      21 21 40 40 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1197.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1900
        1197 1900 0 0 21 40 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 40 40 21
        199 4 2 3 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1447 ordered_query2701
        mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0015 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1197_1927 :
    rowColumnCheck integerGrams directData pair1197 1927 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1927
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1927
      21 21 41 41 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1927
        1197 1927 0 0 21 41 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1448 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 41 41 21
        67 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1448 ordered_query2768
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_1953 :
    rowColumnCheck integerGrams directData pair1197 1953 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1953
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1953
      21 21 42 42 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1197.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1953
        1197 1953 0 0 21 42 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1449 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 42 42 21
        3 2 6 15 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1449 ordered_query2835
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0183 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1197_1978 :
    rowColumnCheck integerGrams directData pair1197 1978 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair1978
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair1978
      21 21 43 43 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair1978
        1197 1978 0 0 21 43 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1450 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 43 43 21
        7 3 3 10 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1450 ordered_query2902
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_2002 :
    rowColumnCheck integerGrams directData pair1197 2002 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair2002
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair2002
      21 21 44 44 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1197.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair2002
        1197 2002 0 0 21 44 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1451 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 44 44 21
        69 2 5 14 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1451 ordered_query2969
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0154 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1197_2025 :
    rowColumnCheck integerGrams directData pair1197 2025 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair2025
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair2025
      21 21 45 45 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair2025
        1197 2025 0 0 21 45 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1452 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 45 45 21
        101 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1452 ordered_query3036
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_2047 :
    rowColumnCheck integerGrams directData pair1197 2047 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair2047
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair2047
      21 21 46 46 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair2047
        1197 2047 0 0 21 46 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1453 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 46 46 21
        103 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1453 ordered_query3103
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_2068 :
    rowColumnCheck integerGrams directData pair1197 2068 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair2068
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair2068
      21 21 47 47 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1197.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair2068
        1197 2068 0 0 21 47 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1454 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 47 47 21
        87 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1454 ordered_query3170
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1197_2088 :
    rowColumnCheck integerGrams directData pair1197 2088 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair2088
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair2088
      21 21 48 48 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1197.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair2088
        1197 2088 0 0 21 48 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1455 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 48 48 21
        95 4 2 3 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1455 ordered_query3237
        mixed_map095 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0015 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1197_2107 :
    rowColumnCheck integerGrams directData pair1197 2107 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair2107
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair2107
      21 21 49 49 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1197.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair2107
        1197 2107 0 0 21 49 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1456 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 49 49 21
        223 4 2 3 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1456 ordered_query3304
        mixed_map223 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0015 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1197_2125 :
    rowColumnCheck integerGrams directData pair1197 2125 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair2125
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair2125
      21 21 50 50 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1197.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair2125
        1197 2125 0 0 21 50 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1457 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 50 50 21
        215 4 2 3 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1457 ordered_query3371
        mixed_map215 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0015 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1197_2142 :
    rowColumnCheck integerGrams directData pair1197 2142 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair2142
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair2142
      21 21 51 51 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair2142
        1197 2142 0 0 21 51 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 51 51 21
        83 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1458 ordered_query3438
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_2158 :
    rowColumnCheck integerGrams directData pair1197 2158 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair2158
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair2158
      21 21 52 52 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1197.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair2158
        1197 2158 0 0 21 52 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1459 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 52 52 21
        19 2 6 15 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1459 ordered_query3505
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0183 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1197_2173 :
    rowColumnCheck integerGrams directData pair1197 2173 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair2173
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair2173
      21 21 53 53 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair2173
        1197 2173 0 0 21 53 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1460 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 53 53 21
        23 3 3 10 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1460 ordered_query3572
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_2187 :
    rowColumnCheck integerGrams directData pair1197 2187 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair2187
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair2187
      21 21 54 54 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1197.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair2187
        1197 2187 0 0 21 54 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1461 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 54 54 21
        85 2 5 14 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1461 ordered_query3639
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0154 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1197_2200 :
    rowColumnCheck integerGrams directData pair1197 2200 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair2200
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair2200
      21 21 55 55 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair2200
        1197 2200 0 0 21 55 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1462 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 55 55 21
        117 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1462 ordered_query3706
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_2212 :
    rowColumnCheck integerGrams directData pair1197 2212 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair2212
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair2212
      21 21 56 56 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair2212
        1197 2212 0 0 21 56 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1463 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 56 56 21
        119 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1463 ordered_query3773
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_2223 :
    rowColumnCheck integerGrams directData pair1197 2223 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair2223
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair2223
      21 21 57 57 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query1197.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair2223
        1197 2223 0 0 21 57 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1464 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 57 57 21
        86 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query1464 ordered_query3840
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_1197_2233 :
    rowColumnCheck integerGrams directData pair1197 2233 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair2233
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair2233
      21 21 58 58 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1197.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair2233
        1197 2233 0 0 21 58 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1465 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 58 58 21
        94 4 2 3 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1465 ordered_query3907
        mixed_map094 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0015 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1197_2242 :
    rowColumnCheck integerGrams directData pair1197 2242 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair2242
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair2242
      21 21 59 59 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1197.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair2242
        1197 2242 0 0 21 59 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1466 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 59 59 21
        222 4 2 3 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1466 ordered_query3974
        mixed_map222 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0015 (by decide +kernel))
  · exact scalar065_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1197_2250 :
    rowColumnCheck integerGrams directData pair1197 2250 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair2250
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair2250
      21 21 60 60 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query1197.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair2250
        1197 2250 0 0 21 60 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 60 60 21
        214 4 2 3 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query1467 ordered_query4041
        mixed_map214 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0015 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_1197_2257 :
    rowColumnCheck integerGrams directData pair1197 2257 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair2257
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair2257
      21 21 61 61 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair2257
        1197 2257 0 0 21 61 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1468 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 61 61 21
        82 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1468 ordered_query4108
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_2263 :
    rowColumnCheck integerGrams directData pair1197 2263 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair2263
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair2263
      21 21 62 62 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1197.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair2263
        1197 2263 0 0 21 62 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 62 62 21
        18 2 6 15 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1469 ordered_query4175
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0183 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1197_2268 :
    rowColumnCheck integerGrams directData pair1197 2268 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair2268
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair2268
      21 21 63 63 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair2268
        1197 2268 0 0 21 63 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1470 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 63 63 21
        22 3 3 10 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1470 ordered_query4242
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_2272 :
    rowColumnCheck integerGrams directData pair1197 2272 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair2272
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair2272
      21 21 64 64 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query1197.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair2272
        1197 2272 0 0 21 64 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1471 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 64 64 21
        84 2 5 14 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query1471 ordered_query4309
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0154 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_1197_2275 :
    rowColumnCheck integerGrams directData pair1197 2275 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair2275
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair2275
      21 21 65 65 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair2275
        1197 2275 0 0 21 65 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1472 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 65 65 21
        116 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1472 ordered_query4376
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1197_2277 :
    rowColumnCheck integerGrams directData pair1197 2277 = true := by
  apply row_decoded_column integerGrams directData pair1197 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1197 pair2277
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair1197 pair2277
      21 21 66 66 234991000459037721666828060
      23630461384664711678333171940
      pair_query1197.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1197 pair2277
        1197 2277 0 0 21 66 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query1197 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_1473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 66 66 21
        118 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query1473 ordered_query4443
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_1198_0004 :
    rowColumnCheck integerGrams directData pair1198 4 = true := by
  apply row_decoded_column integerGrams directData pair1198 pair0004
    4 pair_query0004.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1198 pair0004
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1198 pair0004
      21 22 0 4 0
      0 0 0 0
      pair_query1198.permutations pair_query0004.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1198 pair0004
        1198 4 4 1 14 0 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1198 pair_query0004
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 4 22
        70 2 17 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1407 ordered_query0290
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 4 0 22
        66 2 18 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1411 ordered_query0022
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 0 4 21
        66 2 17 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1474 ordered_query0289
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 4 0 21
        70 2 19 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1478 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1198_0071 :
    rowColumnCheck integerGrams directData pair1198 71 = true := by
  apply row_decoded_column integerGrams directData pair1198 pair0071
    71 pair_query0071.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1198 pair0071
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1198 pair0071
      21 22 1 5 0
      0 0 0 0
      pair_query1198.permutations pair_query0071.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1198 pair0071
        1198 71 4 1 14 1 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1198 pair_query0071
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 1 5 22
        78 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1408 ordered_query0357
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 5 1 22
        74 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1412 ordered_query0089
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 1 5 21
        74 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1475 ordered_query0356
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 5 1 21
        78 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1479 ordered_query0088
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1198_0137 :
    rowColumnCheck integerGrams directData pair1198 137 = true := by
  apply row_decoded_column integerGrams directData pair1198 pair0137
    137 pair_query0137.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1198 pair0137
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1198 pair0137
      21 22 2 6 0
      0 0 0 0
      pair_query1198.permutations pair_query0137.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1198 pair0137
        1198 137 4 1 14 2 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1198 pair_query0137
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 2 6 22
        206 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1409 ordered_query0424
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 6 2 22
        202 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1413 ordered_query0156
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 2 6 21
        202 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1476 ordered_query0423
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 6 2 21
        206 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1480 ordered_query0155
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1198_0202 :
    rowColumnCheck integerGrams directData pair1198 202 = true := by
  apply row_decoded_column integerGrams directData pair1198 pair0202
    202 pair_query0202.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1198 pair0202
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1198 pair0202
      21 22 3 7 0
      0 0 0 0
      pair_query1198.permutations pair_query0202.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1198 pair0202
        1198 202 4 1 14 3 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1198 pair_query0202
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 3 7 22
        198 3 11 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1410 ordered_query0491
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0203 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 7 3 22
        194 3 12 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1414 ordered_query0223
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 3 7 21
        194 3 11 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1477 ordered_query0490
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0204 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 7 3 21
        198 3 13 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1481 ordered_query0222
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1198_0512 :
    rowColumnCheck integerGrams directData pair1198 512 = true := by
  apply row_decoded_column integerGrams directData pair1198 pair0512
    512 pair_query0512.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1198 pair0512
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1198 pair0512
      21 22 8 12 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1198.permutations pair_query0512.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1198 pair0512
        1198 512 4 1 14 10 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1198 pair_query0512
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 12 22
        2 1 15 6 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1415 ordered_query0826
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0606 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 12 8 22
        6 2 18 8 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1419 ordered_query0558
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 8 12 21
        6 2 19 9 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1482 ordered_query0825
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 12 8 21
        2 1 16 5 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1486 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0645 (by decide +kernel))
  · exact scalar065_11

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1198_0571 :
    rowColumnCheck integerGrams directData pair1198 571 = true := by
  apply row_decoded_column integerGrams directData pair1198 pair0571
    571 pair_query0571.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1198 pair0571
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1198 pair0571
      21 22 9 13 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1198.permutations pair_query0571.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1198 pair0571
        1198 571 4 1 14 11 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1198 pair_query0571
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 9 13 22
        10 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1416 ordered_query0893
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 13 9 22
        14 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1420 ordered_query0625
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 9 13 21
        14 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1483 ordered_query0892
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 13 9 21
        10 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1487 ordered_query0624
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1198_0629 :
    rowColumnCheck integerGrams directData pair1198 629 = true := by
  apply row_decoded_column integerGrams directData pair1198 pair0629
    629 pair_query0629.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1198 pair0629
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1198 pair0629
      21 22 10 14 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1198.permutations pair_query0629.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1198 pair0629
        1198 629 4 1 14 12 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1198 pair_query0629
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 10 14 22
        138 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1417 ordered_query0960
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 14 10 22
        142 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1421 ordered_query0692
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 10 14 21
        142 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1484 ordered_query0959
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 14 10 21
        138 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1488 ordered_query0691
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1198_0686 :
    rowColumnCheck integerGrams directData pair1198 686 = true := by
  apply row_decoded_column integerGrams directData pair1198 pair0686
    686 pair_query0686.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1198 pair0686
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1198 pair0686
      21 22 11 15 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1198.permutations pair_query0686.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1198 pair0686
        1198 686 4 1 14 13 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1198 pair_query0686
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 11 15 22
        130 2 12 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1418 ordered_query1027
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 15 11 22
        134 3 12 5 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1422 ordered_query0759
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 11 15 21
        134 3 13 6 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1485 ordered_query1026
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 15 11 21
        130 2 13 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1489 ordered_query0758
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0367 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1198_0956 :
    rowColumnCheck integerGrams directData pair1198 956 = true := by
  apply row_decoded_column integerGrams directData pair1198 pair0956
    956 pair_query0956.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1198 pair0956
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1198 pair0956
      21 22 16 20 0
      0 0 0 0
      pair_query1198.permutations pair_query0956.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1198 pair0956
        1198 956 4 1 14 4 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1198 pair_query0956
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 20 22
        68 1 14 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1423 ordered_query1362
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0584 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 16 22
        64 1 24 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1427 ordered_query1094
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0964 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 16 20 21
        64 1 14 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1490 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0594 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 20 16 21
        68 1 34 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1494 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1364 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1198_1198 :
    rowColumnCheck integerGrams directData pair1198 1198 = true := by
  apply row_decoded_column integerGrams directData pair1198 pair1198
    1198 pair_query1198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1198 pair1198
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1198 pair1198
      21 22 21 22 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query1198.permutations pair_query1198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1198 pair1198
        1198 1198 4 1 14 14 20
        1 1 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query1198 pair_query1198
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 22 22
        0 0 21 22 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query1496
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1429 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 21 22
        4 1 24 24 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query1429 ordered_query1429
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0984 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 21 22 21
        4 1 34 34 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query1495 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1394 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 22 21 21
        0 0 22 21 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query1496 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1495 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_1198_1292 :
    rowColumnCheck integerGrams directData pair1198 1292 = true := by
  apply row_decoded_column integerGrams directData pair1198 pair1292
    1292 pair_query1292.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1198 pair1292
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1198 pair1292
      21 22 23 27 0
      0 0 0 0
      pair_query1198.permutations pair_query1292.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1198 pair1292
        1198 1292 4 1 14 5 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1198 pair_query1292
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 27 22
        100 2 25 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1430 ordered_query1831
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 27 23 22
        96 2 26 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1434 ordered_query1563
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 23 27 21
        96 2 25 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1497 ordered_query1830
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 27 23 21
        100 2 27 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1501 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0776 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1198_1499 :
    rowColumnCheck integerGrams directData pair1198 1499 = true := by
  apply row_decoded_column integerGrams directData pair1198 pair1499
    1499 pair_query1499.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1198 pair1499
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1198 pair1499
      21 22 28 29 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1198.permutations pair_query1499.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1198 pair1499
        1198 1499 4 1 14 15 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1198 pair_query1499
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 29 22
        32 1 35 26 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1435 ordered_query1965
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1426 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 28 22
        36 2 26 22 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1436 ordered_query1898
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 28 29 21
        36 2 27 23 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1502 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 29 28 21
        32 1 36 25 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1503 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1465 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1198_1579 :
    rowColumnCheck integerGrams directData pair1198 1579 = true := by
  apply row_decoded_column integerGrams directData pair1198 pair1579
    1579 pair_query1579.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1198 pair1579
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1198 pair1579
      21 22 30 34 0
      0 0 0 0
      pair_query1198.permutations pair_query1579.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1198 pair1579
        1198 1579 4 1 14 6 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1198 pair_query1579
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 34 22
        102 2 21 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1437 ordered_query2300
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 34 30 22
        98 2 22 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1441 ordered_query2032
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 30 34 21
        98 2 21 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1504 ordered_query2299
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 34 30 21
        102 2 23 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1508 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1198_1751 :
    rowColumnCheck integerGrams directData pair1198 1751 = true := by
  apply row_decoded_column integerGrams directData pair1198 pair1751
    1751 pair_query1751.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1198 pair1751
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1198 pair1751
      21 22 35 36 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1198.permutations pair_query1751.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1198 pair1751
        1198 1751 4 1 14 16 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1198 pair_query1751
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 36 22
        34 1 25 36 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1442 ordered_query2434
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 35 22
        38 2 22 26 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1443 ordered_query2367
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 35 36 21
        38 2 23 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1509 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 36 35 21
        34 1 26 35 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1510 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1075 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1198_1817 :
    rowColumnCheck integerGrams directData pair1198 1817 = true := by
  apply row_decoded_column integerGrams directData pair1198 pair1817
    1817 pair_query1817.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1198 pair1817
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1198 pair1817
      21 22 37 41 0
      0 0 0 0
      pair_query1198.permutations pair_query1817.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1198 pair1817
        1198 1817 4 1 14 7 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1198 pair_query1817
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 37 41 22
        71 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1444 ordered_query2769
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 41 37 22
        67 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1448 ordered_query2501
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 37 41 21
        67 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1511 ordered_query2768
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 41 37 21
        71 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1515 ordered_query2500
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1198_1954 :
    rowColumnCheck integerGrams directData pair1198 1954 = true := by
  apply row_decoded_column integerGrams directData pair1198 pair1954
    1954 pair_query1954.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1198 pair1954
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1198 pair1954
      21 22 42 43 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1198.permutations pair_query1954.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1198 pair1954
        1198 1954 4 1 14 17 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1198 pair_query1954
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 42 43 22
        3 2 6 16 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1449 ordered_query2903
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 43 42 22
        7 3 3 9 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1450 ordered_query2836
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 42 43 21
        7 3 4 10 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1516 ordered_query2902
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 43 42 21
        3 2 7 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1517 ordered_query2835
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0211 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1198_2072 :
    rowColumnCheck integerGrams directData pair1198 2072 = true := by
  apply row_decoded_column integerGrams directData pair1198 pair2072
    2072 pair_query2072.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1198 pair2072
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1198 pair2072
      21 22 47 51 0
      0 0 0 0
      pair_query1198.permutations pair_query2072.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1198 pair2072
        1198 2072 4 1 14 8 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1198 pair_query2072
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 47 51 22
        87 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1454 ordered_query3439
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 51 47 22
        83 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1458 ordered_query3171
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 47 51 21
        83 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1521 ordered_query3438
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 51 47 21
        87 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1525 ordered_query3170
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1198_2159 :
    rowColumnCheck integerGrams directData pair1198 2159 = true := by
  apply row_decoded_column integerGrams directData pair1198 pair2159
    2159 pair_query2159.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1198 pair2159
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1198 pair2159
      21 22 52 53 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1198.permutations pair_query2159.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1198 pair2159
        1198 2159 4 1 14 18 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1198 pair_query2159
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 52 53 22
        19 2 6 16 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1459 ordered_query3573
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 53 52 22
        23 3 3 9 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1460 ordered_query3506
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 52 53 21
        23 3 4 10 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1526 ordered_query3572
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 53 52 21
        19 2 7 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1527 ordered_query3505
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0211 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1198_2227 :
    rowColumnCheck integerGrams directData pair1198 2227 = true := by
  apply row_decoded_column integerGrams directData pair1198 pair2227
    2227 pair_query2227.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1198 pair2227
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1198 pair2227
      21 22 57 61 0
      0 0 0 0
      pair_query1198.permutations pair_query2227.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1198 pair2227
        1198 2227 4 1 14 9 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1198 pair_query2227
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0289 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 57 61 22
        86 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1464 ordered_query4109
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 61 57 22
        82 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1468 ordered_query3841
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 57 61 21
        82 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1531 ordered_query4108
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 61 57 21
        86 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1535 ordered_query3840
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1198_2264 :
    rowColumnCheck integerGrams directData pair1198 2264 = true := by
  apply row_decoded_column integerGrams directData pair1198 pair2264
    2264 pair_query2264.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1198 pair2264
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1198 pair2264
      21 22 62 63 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1198.permutations pair_query2264.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1198 pair2264
        1198 2264 4 1 14 19 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1198 pair_query2264
        holo_map004 holo_dim1 holo_nums1
        entry_holo1_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 62 63 22
        18 2 6 16 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1469 ordered_query4243
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 63 62 22
        22 3 3 9 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1470 ordered_query4176
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 62 63 21
        22 3 4 10 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1536 ordered_query4242
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 63 62 21
        18 2 7 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1537 ordered_query4175
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0211 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1199_0035 :
    rowColumnCheck integerGrams directData pair1199 35 = true := by
  apply row_decoded_column integerGrams directData pair1199 pair0035
    35 pair_query0035.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair0035
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1199 pair0035
      21 23 0 35 0
      0 0 0 0
      pair_query1199.permutations pair_query0035.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1199 pair0035
        1199 35 100 2 10 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1199 pair_query0035
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 35 23
        70 2 17 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1407 ordered_query2368
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 0 23
        34 1 25 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1442 ordered_query0023
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 0 35 21
        34 1 10 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1541 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 35 0 21
        70 2 20 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1576 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1199_0294 :
    rowColumnCheck integerGrams directData pair1199 294 = true := by
  apply row_decoded_column integerGrams directData pair1199 pair0294
    294 pair_query0294.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair0294
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1199 pair0294
      21 23 4 36 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query1199.permutations pair_query0294.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1199 pair0294
        1199 294 100 2 10 8 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1199 pair_query0294
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 4 36 23
        66 2 18 25 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1411 ordered_query2435
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 4 23
        38 2 22 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1443 ordered_query0291
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 4 36 21
        38 2 10 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1545 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 36 4 21
        66 2 20 9 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query1577 ordered_query0289
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_1199_0530 :
    rowColumnCheck integerGrams directData pair1199 530 = true := by
  apply row_decoded_column integerGrams directData pair1199 pair0530
    530 pair_query0530.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair0530
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1199 pair0530
      21 23 8 30 0
      0 0 0 0
      pair_query1199.permutations pair_query0530.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1199 pair0530
        1199 530 100 2 10 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1199 pair_query0530
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 30 23
        2 1 15 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0630 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 8 23
        102 2 21 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1437 ordered_query0559
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 8 30 21
        102 2 10 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1549 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 8 21
        2 1 20 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1571 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0805 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1199_0589 :
    rowColumnCheck integerGrams directData pair1199 589 = true := by
  apply row_decoded_column integerGrams directData pair1199 pair0589
    589 pair_query0589.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair0589
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1199 pair0589
      21 23 9 31 0
      0 0 0 0
      pair_query1199.permutations pair_query0589.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1199 pair0589
        1199 589 100 2 10 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1199 pair_query0589
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 9 31 23
        10 2 12 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1416 ordered_query2100
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 31 9 23
        110 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1438 ordered_query0626
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 9 31 21
        110 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1550 ordered_query2098
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 31 9 21
        10 2 20 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1572 ordered_query0624
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1199_0647 :
    rowColumnCheck integerGrams directData pair1199 647 = true := by
  apply row_decoded_column integerGrams directData pair1199 pair0647
    647 pair_query0647.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair0647
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1199 pair0647
      21 23 10 32 0
      0 0 0 0
      pair_query1199.permutations pair_query0647.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1199 pair0647
        1199 647 100 2 10 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1199 pair_query0647
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 10 32 23
        138 2 12 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1417 ordered_query2167
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 32 10 23
        238 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1439 ordered_query0693
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 10 32 21
        238 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1551 ordered_query2165
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 32 10 21
        138 2 20 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1573 ordered_query0691
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1199_0704 :
    rowColumnCheck integerGrams directData pair1199 704 = true := by
  apply row_decoded_column integerGrams directData pair1199 pair0704
    704 pair_query0704.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair0704
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1199 pair0704
      21 23 11 33 0
      0 0 0 0
      pair_query1199.permutations pair_query0704.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1199 pair0704
        1199 704 100 2 10 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1199 pair_query0704
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 11 33 23
        130 2 12 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1418 ordered_query2234
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 33 11 23
        230 3 15 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1440 ordered_query0760
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 11 33 21
        230 3 7 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1552 ordered_query2232
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 33 11 21
        130 2 20 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1574 ordered_query0758
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1199_0760 :
    rowColumnCheck integerGrams directData pair1199 760 = true := by
  apply row_decoded_column integerGrams directData pair1199 pair0760
    760 pair_query0760.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair0760
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1199 pair0760
      21 23 12 34 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query1199.permutations pair_query0760.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1199 pair0760
        1199 760 100 2 10 9 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1199 pair_query0760
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 12 34 23
        6 2 18 25 28
        1 1 (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1419 ordered_query2301
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 34 12 23
        98 2 22 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1441 ordered_query0827
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 12 34 21
        98 2 10 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1553 ordered_query2299
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 34 12 21
        6 2 20 9 28
        1 1 (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query1575 ordered_query0825
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_1199_0964 :
    rowColumnCheck integerGrams directData pair1199 964 = true := by
  apply row_decoded_column integerGrams directData pair1199 pair0964
    964 pair_query0964.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair0964
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1199 pair0964
      21 23 16 28 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query1199.permutations pair_query0964.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1199 pair0964
        1199 964 100 2 10 11 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1199 pair_query0964
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 28 23
        68 1 14 15 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1423 ordered_query1899
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 16 23
        32 1 35 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1435 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 28 21
        32 1 20 25 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1557 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0825 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 28 16 21
        68 1 5 4 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query1569 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0204 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_1199_1159 :
    rowColumnCheck integerGrams directData pair1199 1159 = true := by
  apply row_decoded_column integerGrams directData pair1199 pair1159
    1159 pair_query1159.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair1159
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1199 pair1159
      21 23 20 29 0
      0 0 0 0
      pair_query1199.permutations pair_query1159.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1199 pair1159
        1199 1159 100 2 10 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1199 pair_query1159
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 29 23
        64 1 24 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1427 ordered_query1966
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0975 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 20 23
        36 2 26 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1436 ordered_query1363
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 20 29 21
        36 2 20 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1561 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 29 20 21
        64 1 5 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1570 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0234 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1199_1199 :
    rowColumnCheck integerGrams directData pair1199 1199 = true := by
  apply row_decoded_column integerGrams directData pair1199 pair1199
    1199 pair_query1199.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair1199
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1199 pair1199
      21 23 21 23 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query1199.permutations pair_query1199.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1199 pair1199
        1199 1199 100 2 10 10 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1199 pair_query1199
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 23 23
        0 0 21 23 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1428 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 21 23
        100 2 25 25 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1430 ordered_query1430
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 21 23 21
        100 2 20 20 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query1562 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 21 21
        0 0 23 21 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1562 (by decide +kernel))
  · exact scalar056_14

theorem coefficient_1199_1248 :
    rowColumnCheck integerGrams directData pair1199 1248 = true := by
  apply row_decoded_column integerGrams directData pair1199 pair1248
    1248 pair_query1248.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair1248
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1199 pair1248
      21 23 22 27 0
      0 0 0 0
      pair_query1199.permutations pair_query1248.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1199 pair1248
        1199 1248 100 2 10 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1199 pair_query1248
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 27 23
        4 1 24 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1429 ordered_query1832
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0975 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 27 22 23
        96 2 26 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1434 ordered_query1497
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 22 27 21
        96 2 20 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1563 ordered_query1830
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 27 22 21
        4 1 5 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1568 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0234 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1199_1957 :
    rowColumnCheck integerGrams directData pair1199 1957 = true := by
  apply row_decoded_column integerGrams directData pair1199 pair1957
    1957 pair_query1957.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair1957
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1199 pair1957
      21 23 42 46 0
      0 0 0 0
      pair_query1199.permutations pair_query1957.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1199 pair1957
        1199 1957 100 2 10 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1199 pair_query1957
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 42 46 23
        3 2 6 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1449 ordered_query3105
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 46 42 23
        103 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1453 ordered_query2837
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 42 46 21
        103 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1583 ordered_query3103
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 46 42 21
        3 2 8 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1587 ordered_query2835
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1199_2162 :
    rowColumnCheck integerGrams directData pair1199 2162 = true := by
  apply row_decoded_column integerGrams directData pair1199 pair2162
    2162 pair_query2162.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair2162
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1199 pair2162
      21 23 52 56 0
      0 0 0 0
      pair_query1199.permutations pair_query2162.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1199 pair2162
        1199 2162 100 2 10 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1199 pair_query2162
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 52 56 23
        19 2 6 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1459 ordered_query3775
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 56 52 23
        119 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1463 ordered_query3507
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 52 56 21
        119 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1593 ordered_query3773
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 56 52 21
        19 2 8 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1597 ordered_query3505
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1199_2267 :
    rowColumnCheck integerGrams directData pair1199 2267 = true := by
  apply row_decoded_column integerGrams directData pair1199 pair2267
    2267 pair_query2267.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1199 pair2267
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1199 pair2267
      21 23 62 66 0
      0 0 0 0
      pair_query1199.permutations pair_query2267.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1199 pair2267
        1199 2267 100 2 10 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1199 pair_query2267
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 62 66 23
        18 2 6 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1469 ordered_query4445
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 66 62 23
        118 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1473 ordered_query4177
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 62 66 21
        118 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1603 ordered_query4443
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 66 62 21
        18 2 8 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1607 ordered_query4175
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1200_0101 :
    rowColumnCheck integerGrams directData pair1200 101 = true := by
  apply row_decoded_column integerGrams directData pair1200 pair0101
    101 pair_query0101.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1200 pair0101
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1200 pair0101
      21 24 1 35 0
      0 0 0 0
      pair_query1200.permutations pair_query0101.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1200 pair0101
        1200 101 108 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1200 pair_query0101
        holo_map108 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 1 35 24
        78 3 11 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1408 ordered_query2369
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 1 24
        34 1 25 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1442 ordered_query0091
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 1 35 21
        34 1 11 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1609 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0475 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 35 1 21
        78 3 14 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1643 ordered_query0088
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1200_0356 :
    rowColumnCheck integerGrams directData pair1200 356 = true := by
  apply row_decoded_column integerGrams directData pair1200 pair0356
    356 pair_query0356.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1200 pair0356
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1200 pair0356
      21 24 5 36 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1200.permutations pair_query0356.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1200 pair0356
        1200 356 108 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1200 pair_query0356
        holo_map108 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 5 36 24
        74 3 12 17 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1412 ordered_query2436
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 5 24
        38 2 22 2 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1443 ordered_query0359
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 5 36 21
        38 2 11 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1613 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 36 5 21
        74 3 14 6 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1644 ordered_query0356
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1200_0531 :
    rowColumnCheck integerGrams directData pair1200 531 = true := by
  apply row_decoded_column integerGrams directData pair1200 pair0531
    531 pair_query0531.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1200 pair0531
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1200 pair0531
      21 24 8 31 0
      0 0 0 0
      pair_query1200.permutations pair_query0531.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1200 pair0531
        1200 531 108 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1200 pair_query0531
        holo_map108 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 31 24
        2 1 15 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query2101
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0631 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 31 8 24
        110 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1438 ordered_query0560
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 8 31 21
        110 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1616 ordered_query2098
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 31 8 21
        2 1 21 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1639 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0845 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1200_0588 :
    rowColumnCheck integerGrams directData pair1200 588 = true := by
  apply row_decoded_column integerGrams directData pair1200 pair0588
    588 pair_query0588.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1200 pair0588
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1200 pair0588
      21 24 9 30 0
      0 0 0 0
      pair_query1200.permutations pair_query0588.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1200 pair0588
        1200 588 108 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1200 pair_query0588
        holo_map108 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 9 30 24
        10 2 12 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1416 ordered_query2034
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 9 24
        102 2 21 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1437 ordered_query0627
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0590 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 9 30 21
        102 2 11 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1617 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0332 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 30 9 21
        10 2 21 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1638 ordered_query0624
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0591 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1200_0648 :
    rowColumnCheck integerGrams directData pair1200 648 = true := by
  apply row_decoded_column integerGrams directData pair1200 pair0648
    648 pair_query0648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1200 pair0648
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1200 pair0648
      21 24 10 33 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1200.permutations pair_query0648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1200 pair0648
        1200 648 108 3 7 3 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1200 pair_query0648
        holo_map108 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 10 33 24
        138 2 12 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1417 ordered_query2235
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 33 10 24
        230 3 15 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1440 ordered_query0694
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 10 33 21
        230 3 10 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1618 ordered_query2232
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 33 10 21
        138 2 22 3 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1641 ordered_query0691
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0619 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1200_0703 :
    rowColumnCheck integerGrams directData pair1200 703 = true := by
  apply row_decoded_column integerGrams directData pair1200 pair0703
    703 pair_query0703.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1200 pair0703
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1200 pair0703
      21 24 11 32 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1200.permutations pair_query0703.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1200 pair0703
        1200 703 108 3 7 4 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1200 pair_query0703
        holo_map108 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 11 32 24
        130 2 12 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1418 ordered_query2168
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 32 11 24
        238 3 15 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1439 ordered_query0761
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 11 32 21
        238 3 9 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1619 ordered_query2165
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 32 11 21
        130 2 23 3 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1640 ordered_query0758
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0647 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1200_0814 :
    rowColumnCheck integerGrams directData pair1200 814 = true := by
  apply row_decoded_column integerGrams directData pair1200 pair0814
    814 pair_query0814.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1200 pair0814
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1200 pair0814
      21 24 13 34 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1200.permutations pair_query0814.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1200 pair0814
        1200 814 108 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1200 pair_query0814
        holo_map108 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 13 34 24
        14 3 12 17 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1420 ordered_query2302
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 34 13 24
        98 2 22 2 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1441 ordered_query0895
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 13 34 21
        98 2 11 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1621 ordered_query2299
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 34 13 21
        14 3 14 6 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1642 ordered_query0892
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
  · exact scalar056_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1200_1014 :
    rowColumnCheck integerGrams directData pair1200 1014 = true := by
  apply row_decoded_column integerGrams directData pair1200 pair1014
    1014 pair_query1014.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1200 pair1014
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1200 pair1014
      21 24 17 28 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1200.permutations pair_query1014.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1200 pair1014
        1200 1014 108 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1200 pair_query1014
        holo_map108 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 17 28 24
        76 2 11 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1424 ordered_query1900
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 17 24
        32 1 35 31 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1435 ordered_query1163
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1431 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 17 28 21
        32 1 21 25 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1625 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0865 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 28 17 21
        76 2 3 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1636 ordered_query1160
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0086 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1200_1200 :
    rowColumnCheck integerGrams directData pair1200 1200 = true := by
  apply row_decoded_column integerGrams directData pair1200 pair1200
    1200 pair_query1200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1200 pair1200
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1200 pair1200
      21 24 21 24 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1200.permutations pair_query1200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1200 pair1200
        1200 1200 108 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1200 pair_query1200
        holo_map108 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 24 24
        0 0 21 24 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query1632
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1431 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 24 21 24
        108 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1431 ordered_query1431
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 21 24 21
        108 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1629 ordered_query1629
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 24 21 21
        0 0 24 21 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1632 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1629 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1201_0166 :
    rowColumnCheck integerGrams directData pair1201 166 = true := by
  apply row_decoded_column integerGrams directData pair1201 pair0166
    166 pair_query0166.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1201 pair0166
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1201 pair0166
      21 25 2 35 0
      0 0 0 0
      pair_query1201.permutations pair_query0166.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1201 pair0166
        1201 166 236 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1201 pair_query0166
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 2 35 25
        206 3 11 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1409 ordered_query2370
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 2 25
        34 1 25 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1442 ordered_query0159
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 2 35 21
        34 1 12 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1677 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 35 2 21
        206 3 14 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1710 ordered_query0155
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1201_0417 :
    rowColumnCheck integerGrams directData pair1201 417 = true := by
  apply row_decoded_column integerGrams directData pair1201 pair0417
    417 pair_query0417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1201 pair0417
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1201 pair0417
      21 25 6 36 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1201.permutations pair_query0417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1201 pair0417
        1201 417 236 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1201 pair_query0417
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 6 36 25
        202 3 12 17 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1413 ordered_query2437
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 6 25
        38 2 22 3 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1443 ordered_query0427
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0619 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 6 36 21
        38 2 12 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1681 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 36 6 21
        202 3 14 6 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1711 ordered_query0423
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1201_0532 :
    rowColumnCheck integerGrams directData pair1201 532 = true := by
  apply row_decoded_column integerGrams directData pair1201 pair0532
    532 pair_query0532.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1201 pair0532
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1201 pair0532
      21 25 8 32 0
      0 0 0 0
      pair_query1201.permutations pair_query0532.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1201 pair0532
        1201 532 236 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1201 pair_query0532
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 32 25
        2 1 15 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query2169
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0632 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 32 8 25
        238 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1439 ordered_query0561
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 8 32 21
        238 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1683 ordered_query2165
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 32 8 21
        2 1 22 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1707 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0885 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1201_0591 :
    rowColumnCheck integerGrams directData pair1201 591 = true := by
  apply row_decoded_column integerGrams directData pair1201 pair0591
    591 pair_query0591.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1201 pair0591
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1201 pair0591
      21 25 9 33 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1201.permutations pair_query0591.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1201 pair0591
        1201 591 236 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1201 pair_query0591
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 9 33 25
        10 2 12 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1416 ordered_query2236
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 33 9 25
        230 3 15 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1440 ordered_query0628
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 9 33 21
        230 3 9 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1684 ordered_query2232
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 33 9 21
        10 2 22 3 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1708 ordered_query0624
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0619 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1201_0645 :
    rowColumnCheck integerGrams directData pair1201 645 = true := by
  apply row_decoded_column integerGrams directData pair1201 pair0645
    645 pair_query0645.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1201 pair0645
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1201 pair0645
      21 25 10 30 0
      0 0 0 0
      pair_query1201.permutations pair_query0645.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1201 pair0645
        1201 645 236 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1201 pair_query0645
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 10 30 25
        138 2 12 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1417 ordered_query2035
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 10 25
        102 2 21 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1437 ordered_query0695
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0591 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 10 30 21
        102 2 12 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1685 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 30 10 21
        138 2 21 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1705 ordered_query0691
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0591 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1201_0702 :
    rowColumnCheck integerGrams directData pair1201 702 = true := by
  apply row_decoded_column integerGrams directData pair1201 pair0702
    702 pair_query0702.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1201 pair0702
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1201 pair0702
      21 25 11 31 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1201.permutations pair_query0702.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1201 pair0702
        1201 702 236 3 7 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1201 pair_query0702
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 11 31 25
        130 2 12 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1418 ordered_query2102
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 31 11 25
        110 3 15 4 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1438 ordered_query0762
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 11 31 21
        110 3 9 16 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1686 ordered_query2098
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 31 11 21
        130 2 22 3 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1706 ordered_query0758
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0619 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1201_0867 :
    rowColumnCheck integerGrams directData pair1201 867 = true := by
  apply row_decoded_column integerGrams directData pair1201 pair0867
    867 pair_query0867.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1201 pair0867
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1201 pair0867
      21 25 14 34 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1201.permutations pair_query0867.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1201 pair0867
        1201 867 236 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1201 pair_query0867
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 14 34 25
        142 3 12 17 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1421 ordered_query2303
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 34 14 25
        98 2 22 3 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1441 ordered_query0963
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0619 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 14 34 21
        98 2 12 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1689 ordered_query2299
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 34 14 21
        142 3 14 6 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1709 ordered_query0959
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1201_1063 :
    rowColumnCheck integerGrams directData pair1201 1063 = true := by
  apply row_decoded_column integerGrams directData pair1201 pair1063
    1063 pair_query1063.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1201 pair1063
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1201 pair1063
      21 25 18 28 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1201.permutations pair_query1063.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1201 pair1063
        1201 1063 236 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1201 pair_query1063
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 18 28 25
        204 2 11 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1425 ordered_query1901
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 18 25
        32 1 35 32 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1435 ordered_query1231
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 18 28 21
        32 1 22 25 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1693 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0905 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 28 18 21
        204 2 3 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1703 ordered_query1227
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0086 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1201_1201 :
    rowColumnCheck integerGrams directData pair1201 1201 = true := by
  apply row_decoded_column integerGrams directData pair1201 pair1201
    1201 pair_query1201.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1201 pair1201
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1201 pair1201
      21 25 21 25 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1201.permutations pair_query1201.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1201 pair1201
        1201 1201 236 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1201 pair_query1201
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 25 25
        0 0 21 25 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query1700
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 25 21 25
        236 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1432 ordered_query1432
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 21 25 21
        236 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1696 ordered_query1696
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 25 21 21
        0 0 25 21 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1700 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1696 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1202_0230 :
    rowColumnCheck integerGrams directData pair1202 230 = true := by
  apply row_decoded_column integerGrams directData pair1202 pair0230
    230 pair_query0230.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1202 pair0230
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1202 pair0230
      21 26 3 35 0
      0 0 0 0
      pair_query1202.permutations pair_query0230.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1202 pair0230
        1202 230 228 3 7 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1202 pair_query0230
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 3 35 26
        198 3 11 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1410 ordered_query2371
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0215 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 3 26
        34 1 25 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1442 ordered_query0227
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 3 35 21
        34 1 13 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1745 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 35 3 21
        198 3 14 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1777 ordered_query0222
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0252 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1202_0477 :
    rowColumnCheck integerGrams directData pair1202 477 = true := by
  apply row_decoded_column integerGrams directData pair1202 pair0477
    477 pair_query0477.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1202 pair0477
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1202 pair0477
      21 26 7 36 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1202.permutations pair_query0477.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1202 pair0477
        1202 477 228 3 7 5 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1202 pair_query0477
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 7 36 26
        194 3 12 17 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1414 ordered_query2438
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 7 26
        38 2 22 4 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1443 ordered_query0495
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0620 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 7 36 21
        38 2 13 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1749 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 36 7 21
        194 3 14 6 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1778 ordered_query0490
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1202_0533 :
    rowColumnCheck integerGrams directData pair1202 533 = true := by
  apply row_decoded_column integerGrams directData pair1202 pair0533
    533 pair_query0533.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1202 pair0533
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1202 pair0533
      21 26 8 33 0
      0 0 0 0
      pair_query1202.permutations pair_query0533.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1202 pair0533
        1202 533 228 3 7 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1202 pair_query0533
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 33 26
        2 1 15 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query2237
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0633 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 33 8 26
        230 3 15 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1440 ordered_query0562
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 8 33 21
        230 3 8 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1750 ordered_query2232
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 33 8 21
        2 1 23 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1775 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0925 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1202_0590 :
    rowColumnCheck integerGrams directData pair1202 590 = true := by
  apply row_decoded_column integerGrams directData pair1202 pair0590
    590 pair_query0590.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1202 pair0590
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1202 pair0590
      21 26 9 32 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1202.permutations pair_query0590.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1202 pair0590
        1202 590 228 3 7 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1202 pair_query0590
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 9 32 26
        10 2 12 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1416 ordered_query2170
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 32 9 26
        238 3 15 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1439 ordered_query0629
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 9 32 21
        238 3 10 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1751 ordered_query2165
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 32 9 21
        10 2 23 3 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1774 ordered_query0624
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0647 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1202_0646 :
    rowColumnCheck integerGrams directData pair1202 646 = true := by
  apply row_decoded_column integerGrams directData pair1202 pair0646
    646 pair_query0646.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1202 pair0646
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1202 pair0646
      21 26 10 31 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1202.permutations pair_query0646.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1202 pair0646
        1202 646 228 3 7 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1202 pair_query0646
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 10 31 26
        138 2 12 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1417 ordered_query2103
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 31 10 26
        110 3 15 3 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1438 ordered_query0696
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 10 31 21
        110 3 10 16 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1752 ordered_query2098
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 31 10 21
        138 2 23 3 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1773 ordered_query0691
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0647 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1202_0701 :
    rowColumnCheck integerGrams directData pair1202 701 = true := by
  apply row_decoded_column integerGrams directData pair1202 pair0701
    701 pair_query0701.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1202 pair0701
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1202 pair0701
      21 26 11 30 0
      0 0 0 0
      pair_query1202.permutations pair_query0701.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1202 pair0701
        1202 701 228 3 7 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1202 pair_query0701
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 11 30 26
        130 2 12 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1418 ordered_query2036
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 11 26
        102 2 21 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1437 ordered_query0763
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0592 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 11 30 21
        102 2 13 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1753 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 30 11 21
        130 2 21 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1772 ordered_query0758
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0591 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1202_0919 :
    rowColumnCheck integerGrams directData pair1202 919 = true := by
  apply row_decoded_column integerGrams directData pair1202 pair0919
    919 pair_query0919.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1202 pair0919
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1202 pair0919
      21 26 15 34 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1202.permutations pair_query0919.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1202 pair0919
        1202 919 228 3 7 6 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1202 pair_query0919
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 15 34 26
        134 3 12 17 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1422 ordered_query2304
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 34 15 26
        98 2 22 4 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1441 ordered_query1031
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0620 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 15 34 21
        98 2 13 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1757 ordered_query2299
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 34 15 21
        134 3 14 6 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1776 ordered_query1026
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0258 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1202_1111 :
    rowColumnCheck integerGrams directData pair1202 1111 = true := by
  apply row_decoded_column integerGrams directData pair1202 pair1111
    1111 pair_query1111.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1202 pair1111
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1202 pair1111
      21 26 19 28 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1202.permutations pair_query1111.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1202 pair1111
        1202 1111 228 3 7 8 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1202 pair_query1111
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 19 28 26
        196 2 11 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1426 ordered_query1902
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 19 26
        32 1 35 33 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1435 ordered_query1299
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 19 28 21
        32 1 23 25 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1761 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0945 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 28 19 21
        196 2 3 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1770 ordered_query1294
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0086 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1202_1202 :
    rowColumnCheck integerGrams directData pair1202 1202 = true := by
  apply row_decoded_column integerGrams directData pair1202 pair1202
    1202 pair_query1202.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1202 pair1202
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1202 pair1202
      21 26 21 26 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1202.permutations pair_query1202.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1202 pair1202
        1202 1202 228 3 7 7 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1202 pair_query1202
        holo_map228 holo_dim3 holo_nums3
        entry_holo3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 26 26
        0 0 21 26 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query1768
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 26 21 26
        228 3 17 17 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1433 ordered_query1433
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 21 26 21
        228 3 14 14 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1763 ordered_query1763
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 26 21 21
        0 0 26 21 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1768 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1763 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1203_0036 :
    rowColumnCheck integerGrams directData pair1203 36 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair0036
    36 pair_query0036.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair0036
    23865452385123749400000000000 0 4
    ((-43959003320686355992444273920) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair0036
      21 27 0 36 (-43959003320686355992444273920)
      (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520)
      pair_query1203.permutations pair_query0036.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair0036
        1203 36 96 2 13 0 14
        1 1 (-43959003320686355992444273920) (-43959003320686355992444273920)
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query0036
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 36 27
        70 2 17 27 28
        1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query1407 ordered_query2439
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 0 27
        38 2 22 0 28
        (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query1443 ordered_query0027
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 0 36 21
        38 2 17 27 28
        1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query1809 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 36 0 21
        70 2 22 0 28
        (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query1845 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
  · exact scalar056_10

theorem coefficient_1203_0293 :
    rowColumnCheck integerGrams directData pair1203 293 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair0293
    293 pair_query0293.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair0293
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair0293
      21 27 4 35 0
      0 0 0 0
      pair_query1203.permutations pair_query0293.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair0293
        1203 293 96 2 13 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query0293
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 4 35 27
        66 2 18 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1411 ordered_query2372
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0530 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 4 27
        34 1 25 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1442 ordered_query0295
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 4 35 21
        34 1 14 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1813 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 35 4 21
        66 2 23 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1844 ordered_query0289
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0653 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1203_0534 :
    rowColumnCheck integerGrams directData pair1203 534 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair0534
    534 pair_query0534.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair0534
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair0534
      21 27 8 34 0
      0 0 0 0
      pair_query1203.permutations pair_query0534.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair0534
        1203 534 96 2 13 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query0534
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 34 27
        2 1 15 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query2305
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0634 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 34 8 27
        98 2 22 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1441 ordered_query0563
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0624 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 8 34 21
        98 2 19 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1817 ordered_query2299
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 34 8 21
        2 1 24 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1843 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0965 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1203_0756 :
    rowColumnCheck integerGrams directData pair1203 756 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair0756
    756 pair_query0756.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair0756
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair0756
      21 27 12 30 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query1203.permutations pair_query0756.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair0756
        1203 756 96 2 13 1 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query0756
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 12 30 27
        6 2 18 24 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1419 ordered_query2037
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 12 27
        102 2 21 9 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1437 ordered_query0831
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0597 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 12 30 21
        102 2 18 24 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1821 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 30 12 21
        6 2 21 9 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1839 ordered_query0825
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0597 (by decide +kernel))
  · exact scalar056_00

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1203_0811 :
    rowColumnCheck integerGrams directData pair1203 811 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair0811
    811 pair_query0811.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair0811
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair0811
      21 27 13 31 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1203.permutations pair_query0811.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair0811
        1203 811 96 2 13 2 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query0811
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 13 31 27
        14 3 12 16 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1420 ordered_query2104
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 31 13 27
        110 3 15 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1438 ordered_query0898
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 13 31 21
        110 3 12 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1822 ordered_query2098
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 31 13 21
        14 3 15 6 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1840 ordered_query0892
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1203_0865 :
    rowColumnCheck integerGrams directData pair1203 865 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair0865
    865 pair_query0865.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair0865
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair0865
      21 27 14 32 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1203.permutations pair_query0865.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair0865
        1203 865 96 2 13 3 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query0865
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 14 32 27
        142 3 12 16 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1421 ordered_query2171
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 32 14 27
        238 3 15 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1439 ordered_query0965
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 14 32 21
        238 3 12 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1823 ordered_query2165
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 32 14 21
        142 3 15 6 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1841 ordered_query0959
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1203_0918 :
    rowColumnCheck integerGrams directData pair1203 918 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair0918
    918 pair_query0918.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair0918
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair0918
      21 27 15 33 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1203.permutations pair_query0918.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair0918
        1203 918 96 2 13 4 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query0918
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 15 33 27
        134 3 12 16 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1422 ordered_query2238
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 33 15 27
        230 3 15 6 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1440 ordered_query1032
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 15 33 21
        230 3 12 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1824 ordered_query2232
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 33 15 21
        134 3 15 6 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1842 ordered_query1026
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1203_0965 :
    rowColumnCheck integerGrams directData pair1203 965 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair0965
    965 pair_query0965.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair0965
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair0965
      21 27 16 29 0
      0 0 0 0
      pair_query1203.permutations pair_query0965.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair0965
        1203 965 96 2 13 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query0965
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 29 27
        68 1 14 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1423 ordered_query1970
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 16 27
        36 2 26 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1436 ordered_query1099
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 16 29 21
        36 2 21 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1825 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 29 16 21
        68 1 25 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1838 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1004 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1203_1158 :
    rowColumnCheck integerGrams directData pair1203 1158 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair1158
    1158 pair_query1158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair1158
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair1158
      21 27 20 28 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query1203.permutations pair_query1158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair1158
        1203 1158 96 2 13 12 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query1158
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 28 27
        64 1 24 25 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1427 ordered_query1903
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0985 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 20 27
        32 1 35 34 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1435 ordered_query1367
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 20 28 21
        32 1 24 25 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1829 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0985 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 28 20 21
        64 1 35 34 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1837 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1434 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_1203_1203 :
    rowColumnCheck integerGrams directData pair1203 1203 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair1203
    1203 pair_query1203.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair1203
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair1203
      21 27 21 27 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1203.permutations pair_query1203.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair1203
        1203 1203 96 2 13 13 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query1203
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 27 27
        0 0 21 27 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query1836
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 27 21 27
        96 2 26 26 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1434 ordered_query1434
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 21 27 21
        96 2 23 23 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1830 ordered_query1830
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 27 21 21
        0 0 27 21 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1836 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1830 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_1203_1244 :
    rowColumnCheck integerGrams directData pair1203 1244 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair1244
    1244 pair_query1244.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair1244
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair1244
      21 27 22 23 0
      0 0 0 0
      pair_query1203.permutations pair_query1244.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair1244
        1203 1244 96 2 13 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query1244
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 23 27
        4 1 24 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1429 ordered_query1568
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0965 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 22 27
        100 2 25 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1430 ordered_query1501
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 22 23 21
        100 2 22 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1831 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 23 22 21
        4 1 15 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1832 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0634 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1203_1981 :
    rowColumnCheck integerGrams directData pair1203 1981 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair1981
    1981 pair_query1981.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair1981
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair1981
      21 27 43 46 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1203.permutations pair_query1981.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair1981
        1203 1981 96 2 13 5 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query1981
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 43 46 27
        7 3 3 13 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1450 ordered_query3109
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 46 43 27
        103 3 5 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1453 ordered_query2908
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 43 46 21
        103 3 3 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1852 ordered_query3103
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 46 43 21
        7 3 5 10 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1855 ordered_query2902
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1203_2176 :
    rowColumnCheck integerGrams directData pair1203 2176 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair2176
    2176 pair_query2176.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair2176
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair2176
      21 27 53 56 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1203.permutations pair_query2176.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair2176
        1203 2176 96 2 13 6 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query2176
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 53 56 27
        23 3 3 13 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1460 ordered_query3779
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 56 53 27
        119 3 5 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1463 ordered_query3578
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 53 56 21
        119 3 3 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1862 ordered_query3773
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 56 53 21
        23 3 5 10 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1865 ordered_query3572
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1203_2271 :
    rowColumnCheck integerGrams directData pair1203 2271 = true := by
  apply row_decoded_column integerGrams directData pair1203 pair2271
    2271 pair_query2271.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1203 pair2271
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1203 pair2271
      21 27 63 66 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1203.permutations pair_query2271.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1203 pair2271
        1203 2271 96 2 13 7 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1203 pair_query2271
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 63 66 27
        22 3 3 13 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1470 ordered_query4449
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 66 63 27
        118 3 5 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1473 ordered_query4248
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 63 66 21
        118 3 3 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1872 ordered_query4443
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 66 63 21
        22 3 5 10 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1875 ordered_query4242
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1204_0030 :
    rowColumnCheck integerGrams directData pair1204 30 = true := by
  apply row_decoded_column integerGrams directData pair1204 pair0030
    30 pair_query0030.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair0030
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1204 pair0030
      21 28 0 30 0
      0 0 0 0
      pair_query1204.permutations pair_query0030.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1204 pair0030
        1204 30 32 1 15 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1204 pair_query0030
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 30 28
        70 2 17 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1407 ordered_query2038
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 0 28
        102 2 21 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1437 ordered_query0028
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0588 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 0 30 21
        102 2 17 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1876 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 30 0 21
        70 2 21 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1906 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0588 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1204_0097 :
    rowColumnCheck integerGrams directData pair1204 97 = true := by
  apply row_decoded_column integerGrams directData pair1204 pair0097
    97 pair_query0097.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair0097
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1204 pair0097
      21 28 1 31 0
      0 0 0 0
      pair_query1204.permutations pair_query0097.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1204 pair0097
        1204 97 32 1 15 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1204 pair_query0097
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 1 31 28
        78 3 11 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1408 ordered_query2105
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 31 1 28
        110 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1438 ordered_query0095
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 1 31 21
        110 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1877 ordered_query2098
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 31 1 21
        78 3 15 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1907 ordered_query0088
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1204_0163 :
    rowColumnCheck integerGrams directData pair1204 163 = true := by
  apply row_decoded_column integerGrams directData pair1204 pair0163
    163 pair_query0163.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair0163
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1204 pair0163
      21 28 2 32 0
      0 0 0 0
      pair_query1204.permutations pair_query0163.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1204 pair0163
        1204 163 32 1 15 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1204 pair_query0163
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 2 32 28
        206 3 11 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1409 ordered_query2172
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 32 2 28
        238 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1439 ordered_query0162
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 2 32 21
        238 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1878 ordered_query2165
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 32 2 21
        206 3 15 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1908 ordered_query0155
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1204_0228 :
    rowColumnCheck integerGrams directData pair1204 228 = true := by
  apply row_decoded_column integerGrams directData pair1204 pair0228
    228 pair_query0228.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair0228
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1204 pair0228
      21 28 3 33 0
      0 0 0 0
      pair_query1204.permutations pair_query0228.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1204 pair0228
        1204 228 32 1 15 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1204 pair_query0228
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 3 33 28
        198 3 11 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1410 ordered_query2239
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 33 3 28
        230 3 15 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1440 ordered_query0229
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 3 33 21
        230 3 11 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1879 ordered_query2232
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 33 3 21
        198 3 15 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1909 ordered_query0222
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0270 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1204_0292 :
    rowColumnCheck integerGrams directData pair1204 292 = true := by
  apply row_decoded_column integerGrams directData pair1204 pair0292
    292 pair_query0292.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair0292
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1204 pair0292
      21 28 4 34 0
      0 0 0 0
      pair_query1204.permutations pair_query0292.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1204 pair0292
        1204 292 32 1 15 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1204 pair_query0292
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 4 34 28
        66 2 18 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1411 ordered_query2306
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 34 4 28
        98 2 22 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1441 ordered_query0296
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 4 34 21
        98 2 18 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1880 ordered_query2299
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 34 4 21
        66 2 22 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1910 ordered_query0289
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1204_0535 :
    rowColumnCheck integerGrams directData pair1204 535 = true := by
  apply row_decoded_column integerGrams directData pair1204 pair0535
    535 pair_query0535.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair0535
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1204 pair0535
      21 28 8 35 0
      0 0 0 0
      pair_query1204.permutations pair_query0535.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1204 pair0535
        1204 535 32 1 15 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1204 pair_query0535
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 35 28
        2 1 15 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query2373
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0635 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 8 28
        34 1 25 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1442 ordered_query0564
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 8 35 21
        34 1 15 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1884 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0635 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 35 8 21
        2 1 25 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1911 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1005 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1204_0762 :
    rowColumnCheck integerGrams directData pair1204 762 = true := by
  apply row_decoded_column integerGrams directData pair1204 pair0762
    762 pair_query0762.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair0762
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1204 pair0762
      21 28 12 36 0
      0 0 0 0
      pair_query1204.permutations pair_query0762.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1204 pair0762
        1204 762 32 1 15 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1204 pair_query0762
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 12 36 28
        6 2 18 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1419 ordered_query2440
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 12 28
        38 2 22 9 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1443 ordered_query0832
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 12 36 21
        38 2 18 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1888 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 36 12 21
        6 2 22 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1912 ordered_query0825
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1204_0959 :
    rowColumnCheck integerGrams directData pair1204 959 = true := by
  apply row_decoded_column integerGrams directData pair1204 pair0959
    959 pair_query0959.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair0959
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1204 pair0959
      21 28 16 23 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1204.permutations pair_query0959.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1204 pair0959
        1204 959 32 1 15 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1204 pair_query0959
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 23 28
        68 1 14 5 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1423 ordered_query1569
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 16 28
        100 2 25 24 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1430 ordered_query1100
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 16 23 21
        100 2 21 20 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1892 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 23 16 21
        68 1 15 4 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1899 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0604 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1204_1010 :
    rowColumnCheck integerGrams directData pair1204 1010 = true := by
  apply row_decoded_column integerGrams directData pair1204 pair1010
    1010 pair_query1010.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair1010
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1204 pair1010
      21 28 17 24 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1204.permutations pair_query1010.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1204 pair1010
        1204 1010 32 1 15 11 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1204 pair_query1010
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 17 24 28
        76 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1424 ordered_query1636
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 24 17 28
        108 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1431 ordered_query1167
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 17 24 21
        108 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1893 ordered_query1629
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 24 17 21
        76 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1900 ordered_query1160
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1204_1060 :
    rowColumnCheck integerGrams directData pair1204 1060 = true := by
  apply row_decoded_column integerGrams directData pair1204 pair1060
    1060 pair_query1060.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair1060
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1204 pair1060
      21 28 18 25 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1204.permutations pair_query1060.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1204 pair1060
        1204 1060 32 1 15 12 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1204 pair_query1060
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 18 25 28
        204 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1425 ordered_query1703
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 25 18 28
        236 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1432 ordered_query1234
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 18 25 21
        236 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1894 ordered_query1696
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 25 18 21
        204 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1901 ordered_query1227
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1204_1109 :
    rowColumnCheck integerGrams directData pair1204 1109 = true := by
  apply row_decoded_column integerGrams directData pair1204 pair1109
    1109 pair_query1109.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair1109
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1204 pair1109
      21 28 19 26 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1204.permutations pair_query1109.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1204 pair1109
        1204 1109 32 1 15 13 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1204 pair_query1109
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 19 26 28
        196 2 11 3 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1426 ordered_query1770
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 26 19 28
        228 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1433 ordered_query1301
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 19 26 21
        228 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1895 ordered_query1763
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 26 19 21
        196 2 12 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1902 ordered_query1294
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0338 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1204_1157 :
    rowColumnCheck integerGrams directData pair1204 1157 = true := by
  apply row_decoded_column integerGrams directData pair1204 pair1157
    1157 pair_query1157.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair1157
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1204 pair1157
      21 28 20 27 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1204.permutations pair_query1157.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1204 pair1157
        1204 1157 32 1 15 14 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1204 pair_query1157
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 27 28
        64 1 24 35 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1427 ordered_query1837
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0995 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 27 20 28
        96 2 26 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1434 ordered_query1368
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 20 27 21
        96 2 22 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1896 ordered_query1830
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 27 20 21
        64 1 25 34 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1903 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1034 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1204_1204 :
    rowColumnCheck integerGrams directData pair1204 1204 = true := by
  apply row_decoded_column integerGrams directData pair1204 pair1204
    1204 pair_query1204.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair1204
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1204 pair1204
      21 28 21 28 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query1204.permutations pair_query1204.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1204 pair1204
        1204 1204 32 1 15 15 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query1204 pair_query1204
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 28 28
        0 0 21 28 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query1904
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 21 28
        32 1 35 35 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query1435 ordered_query1435
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 21 28 21
        32 1 25 25 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query1897 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 28 21 21
        0 0 28 21 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query1904 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1897 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_1204_1250 :
    rowColumnCheck integerGrams directData pair1204 1250 = true := by
  apply row_decoded_column integerGrams directData pair1204 pair1250
    1250 pair_query1250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair1250
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1204 pair1250
      21 28 22 29 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1204.permutations pair_query1250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1204 pair1250
        1204 1250 32 1 15 16 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1204 pair_query1250
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 29 28
        4 1 24 35 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1429 ordered_query1971
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0995 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 22 28
        36 2 26 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1436 ordered_query1502
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 22 29 21
        36 2 22 23 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1898 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 29 22 21
        4 1 25 34 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1905 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1034 (by decide +kernel))
  · exact scalar065_13

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1204_1822 :
    rowColumnCheck integerGrams directData pair1204 1822 = true := by
  apply row_decoded_column integerGrams directData pair1204 pair1822
    1822 pair_query1822.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair1822
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1204 pair1822
      21 28 37 46 0
      0 0 0 0
      pair_query1204.permutations pair_query1822.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1204 pair1822
        1204 1822 32 1 15 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1204 pair_query1822
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 37 46 28
        71 3 2 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1444 ordered_query3110
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 46 37 28
        103 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1453 ordered_query2507
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 37 46 21
        103 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1913 ordered_query3103
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 46 37 21
        71 3 5 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1922 ordered_query2500
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1204_2003 :
    rowColumnCheck integerGrams directData pair1204 2003 = true := by
  apply row_decoded_column integerGrams directData pair1204 pair2003
    2003 pair_query2003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair2003
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1204 pair2003
      21 28 44 45 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1204.permutations pair_query2003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1204 pair2003
        1204 2003 32 1 15 17 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1204 pair_query2003
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 44 45 28
        69 2 5 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1451 ordered_query3043
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 45 44 28
        101 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1452 ordered_query2976
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 44 45 21
        101 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1920 ordered_query3036
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 45 44 21
        69 2 6 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1921 ordered_query2969
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0182 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1204_2077 :
    rowColumnCheck integerGrams directData pair1204 2077 = true := by
  apply row_decoded_column integerGrams directData pair1204 pair2077
    2077 pair_query2077.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair2077
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1204 pair2077
      21 28 47 56 0
      0 0 0 0
      pair_query1204.permutations pair_query2077.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1204 pair2077
        1204 2077 32 1 15 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1204 pair_query2077
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 47 56 28
        87 3 2 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1454 ordered_query3780
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 56 47 28
        119 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1463 ordered_query3177
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 47 56 21
        119 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1923 ordered_query3773
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 56 47 21
        87 3 5 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1932 ordered_query3170
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1204_2188 :
    rowColumnCheck integerGrams directData pair1204 2188 = true := by
  apply row_decoded_column integerGrams directData pair1204 pair2188
    2188 pair_query2188.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair2188
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1204 pair2188
      21 28 54 55 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1204.permutations pair_query2188.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1204 pair2188
        1204 2188 32 1 15 18 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1204 pair_query2188
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 54 55 28
        85 2 5 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1461 ordered_query3713
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 55 54 28
        117 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1462 ordered_query3646
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 54 55 21
        117 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1930 ordered_query3706
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 55 54 21
        85 2 6 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1931 ordered_query3639
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0182 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1204_2232 :
    rowColumnCheck integerGrams directData pair1204 2232 = true := by
  apply row_decoded_column integerGrams directData pair1204 pair2232
    2232 pair_query2232.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair2232
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1204 pair2232
      21 28 57 66 0
      0 0 0 0
      pair_query1204.permutations pair_query2232.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1204 pair2232
        1204 2232 32 1 15 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1204 pair_query2232
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 57 66 28
        86 3 2 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1464 ordered_query4450
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 66 57 28
        118 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1473 ordered_query3847
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 57 66 21
        118 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1933 ordered_query4443
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 66 57 21
        86 3 5 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1942 ordered_query3840
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1204_2273 :
    rowColumnCheck integerGrams directData pair1204 2273 = true := by
  apply row_decoded_column integerGrams directData pair1204 pair2273
    2273 pair_query2273.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1204 pair2273
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1204 pair2273
      21 28 64 65 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1204.permutations pair_query2273.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1204 pair2273
        1204 2273 32 1 15 19 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1204 pair_query2273
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 64 65 28
        84 2 5 15 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1471 ordered_query4383
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 65 64 28
        116 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1472 ordered_query4316
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 64 65 21
        116 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1940 ordered_query4376
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 65 64 21
        84 2 6 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1941 ordered_query4309
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0182 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1205_0034 :
    rowColumnCheck integerGrams directData pair1205 34 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair0034
    34 pair_query0034.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair0034
    23865452385123749400000000000 0 (-4)
    (43959003320686355992444273920 + (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair0034
      21 29 0 34 43959003320686355992444273920
      12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520
      pair_query1205.permutations pair_query0034.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair0034
        1205 34 36 2 13 0 14
        (-1) 1 (-43959003320686355992444273920) 43959003320686355992444273920
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query0034
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 34 29
        70 2 17 26 28
        1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1407 ordered_query2307
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 34 0 29
        98 2 22 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1441 ordered_query0029
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 0 34 21
        98 2 17 27 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1943 ordered_query2299
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 34 0 21
        70 2 23 0 28
        (-1) 1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1977 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0644 (by decide +kernel))
  · exact scalar056_04

theorem coefficient_1205_0288 :
    rowColumnCheck integerGrams directData pair1205 288 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair0288
    288 pair_query0288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair0288
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair0288
      21 29 4 30 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query1205.permutations pair_query0288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair0288
        1205 288 36 2 13 1 14
        (-1) 1 (-48757056057902854962638029692) 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query0288
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 4 30 29
        66 2 18 24 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1411 ordered_query2039
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 4 29
        102 2 21 8 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1437 ordered_query0297
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 4 30 21
        102 2 19 24 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1947 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 30 4 21
        66 2 21 9 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1973 ordered_query0289
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0597 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_1205_0351 :
    rowColumnCheck integerGrams directData pair1205 351 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair0351
    351 pair_query0351.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair0351
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair0351
      21 29 5 31 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1205.permutations pair_query0351.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair0351
        1205 351 36 2 13 2 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query0351
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 5 31 29
        74 3 12 16 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1412 ordered_query2106
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 31 5 29
        110 3 15 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1438 ordered_query0364
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 5 31 21
        110 3 13 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1948 ordered_query2098
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 31 5 21
        74 3 15 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1974 ordered_query0356
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1205_0413 :
    rowColumnCheck integerGrams directData pair1205 413 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair0413
    413 pair_query0413.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair0413
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair0413
      21 29 6 32 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1205.permutations pair_query0413.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair0413
        1205 413 36 2 13 3 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query0413
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 6 32 29
        202 3 12 16 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1413 ordered_query2173
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 32 6 29
        238 3 15 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1439 ordered_query0431
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 6 32 21
        238 3 13 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1949 ordered_query2165
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 32 6 21
        202 3 15 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1975 ordered_query0423
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1205_0474 :
    rowColumnCheck integerGrams directData pair1205 474 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair0474
    474 pair_query0474.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair0474
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair0474
      21 29 7 33 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1205.permutations pair_query0474.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair0474
        1205 474 36 2 13 4 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query0474
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 7 33 29
        194 3 12 16 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1414 ordered_query2240
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 33 7 29
        230 3 15 5 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1440 ordered_query0498
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 7 33 21
        230 3 13 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1950 ordered_query2232
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 33 7 21
        194 3 15 6 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1976 ordered_query0490
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0276 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1205_0536 :
    rowColumnCheck integerGrams directData pair1205 536 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair0536
    536 pair_query0536.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair0536
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair0536
      21 29 8 36 0
      0 0 0 0
      pair_query1205.permutations pair_query0536.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair0536
        1205 536 36 2 13 8 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query0536
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 36 29
        2 1 15 36 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query2441
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 8 29
        38 2 22 8 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1443 ordered_query0565
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0624 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 8 36 21
        38 2 19 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1951 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 36 8 21
        2 1 26 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1979 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1045 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1205_0761 :
    rowColumnCheck integerGrams directData pair1205 761 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair0761
    761 pair_query0761.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair0761
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair0761
      21 29 12 35 0
      0 0 0 0
      pair_query1205.permutations pair_query0761.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair0761
        1205 761 36 2 13 9 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query0761
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 12 35 29
        6 2 18 26 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1419 ordered_query2374
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0530 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 12 29
        34 1 25 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1442 ordered_query0833
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 12 35 21
        34 1 16 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1955 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0675 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 35 12 21
        6 2 23 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1978 ordered_query0825
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0653 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1205_0963 :
    rowColumnCheck integerGrams directData pair1205 963 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair0963
    963 pair_query0963.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair0963
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair0963
      21 29 16 27 0
      0 0 0 0
      pair_query1205.permutations pair_query0963.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair0963
        1205 963 36 2 13 11 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query0963
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 27 29
        68 1 14 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1423 ordered_query1838
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0585 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 27 16 29
        96 2 26 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1434 ordered_query1101
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 16 27 21
        96 2 21 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1959 ordered_query1830
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 27 16 21
        68 1 35 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1970 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1404 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1205_1153 :
    rowColumnCheck integerGrams directData pair1205 1153 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair1153
    1153 pair_query1153.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair1153
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair1153
      21 29 20 23 0
      0 0 0 0
      pair_query1205.permutations pair_query1153.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair1153
        1205 1153 36 2 13 10 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query1153
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 23 29
        64 1 24 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1427 ordered_query1570
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0965 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 20 29
        100 2 25 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1430 ordered_query1369
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0726 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 20 23 21
        100 2 23 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1963 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 23 20 21
        64 1 15 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1966 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0634 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1205_1205 :
    rowColumnCheck integerGrams directData pair1205 1205 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair1205
    1205 pair_query1205.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair1205
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair1205
      21 29 21 29 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1205.permutations pair_query1205.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair1205
        1205 1205 36 2 13 13 14
        (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query1205
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 29 29
        0 0 21 29 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query1972
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 21 29
        36 2 26 26 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1436 ordered_query1436
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 21 29 21
        36 2 23 23 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1964 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 29 21 21
        0 0 29 21 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1972 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1964 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_1205_1249 :
    rowColumnCheck integerGrams directData pair1205 1249 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair1249
    1249 pair_query1249.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair1249
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair1249
      21 29 22 28 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query1205.permutations pair_query1249.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair1249
        1205 1249 36 2 13 12 14
        (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query1249
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 28 29
        4 1 24 25 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1429 ordered_query1905
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0985 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 22 29
        32 1 35 36 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1435 ordered_query1503
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 22 28 21
        32 1 26 25 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1965 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 28 22 21
        4 1 35 34 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1971 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1434 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_1205_1932 :
    rowColumnCheck integerGrams directData pair1205 1932 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair1932
    1932 pair_query1932.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair1932
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair1932
      21 29 41 46 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1205.permutations pair_query1932.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair1932
        1205 1932 36 2 13 5 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query1932
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 41 46 29
        67 3 3 13 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1448 ordered_query3111
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 46 41 29
        103 3 5 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1453 ordered_query2776
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 41 46 21
        103 3 4 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1984 ordered_query3103
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 46 41 21
        67 3 5 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1989 ordered_query2768
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1205_2147 :
    rowColumnCheck integerGrams directData pair1205 2147 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair2147
    2147 pair_query2147.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair2147
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair2147
      21 29 51 56 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1205.permutations pair_query2147.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair2147
        1205 2147 36 2 13 6 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query2147
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 51 56 29
        83 3 3 13 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1458 ordered_query3781
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 56 51 29
        119 3 5 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1463 ordered_query3446
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 51 56 21
        119 3 4 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1994 ordered_query3773
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 56 51 21
        83 3 5 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1999 ordered_query3438
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1205_2262 :
    rowColumnCheck integerGrams directData pair1205 2262 = true := by
  apply row_decoded_column integerGrams directData pair1205 pair2262
    2262 pair_query2262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1205 pair2262
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1205 pair2262
      21 29 61 66 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1205.permutations pair_query2262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1205 pair2262
        1205 2262 36 2 13 7 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1205 pair_query2262
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 61 66 29
        82 3 3 13 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1468 ordered_query4451
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 66 61 29
        118 3 5 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1473 ordered_query4116
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 61 66 21
        118 3 4 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2004 ordered_query4443
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 66 61 21
        82 3 5 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2009 ordered_query4108
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1206_0028 :
    rowColumnCheck integerGrams directData pair1206 28 = true := by
  apply row_decoded_column integerGrams directData pair1206 pair0028
    28 pair_query0028.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1206 pair0028
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1206 pair0028
      21 30 0 28 0
      0 0 0 0
      pair_query1206.permutations pair_query0028.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1206 pair0028
        1206 28 102 2 11 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1206 pair_query0028
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 28 30
        70 2 17 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1407 ordered_query1906
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 0 30
        32 1 35 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1435 ordered_query0030
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1400 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 0 28 21
        32 1 10 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2010 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0425 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 28 0 21
        70 2 24 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2038 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1206_0287 :
    rowColumnCheck integerGrams directData pair1206 287 = true := by
  apply row_decoded_column integerGrams directData pair1206 pair0287
    287 pair_query0287.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1206 pair0287
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1206 pair0287
      21 30 4 29 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query1206.permutations pair_query0287.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1206 pair0287
        1206 287 102 2 11 8 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query1206 pair_query0287
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 4 29 30
        66 2 18 21 28
        (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1411 ordered_query1973
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 4 30
        36 2 26 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1436 ordered_query0298
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 4 29 21
        36 2 10 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2014 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 29 4 21
        66 2 24 9 28
        1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query2039 ordered_query0289
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_1206_0523 :
    rowColumnCheck integerGrams directData pair1206 523 = true := by
  apply row_decoded_column integerGrams directData pair1206 pair0523
    523 pair_query0523.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1206 pair0523
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1206 pair0523
      21 30 8 23 0
      0 0 0 0
      pair_query1206.permutations pair_query0523.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1206 pair0523
        1206 523 102 2 11 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1206 pair_query0523
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 23 30
        2 1 15 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query1571
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0620 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 8 30
        100 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1430 ordered_query0566
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 8 23 21
        100 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2018 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 23 8 21
        2 1 30 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2033 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1205 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1206_0582 :
    rowColumnCheck integerGrams directData pair1206 582 = true := by
  apply row_decoded_column integerGrams directData pair1206 pair0582
    582 pair_query0582.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1206 pair0582
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1206 pair0582
      21 30 9 24 0
      0 0 0 0
      pair_query1206.permutations pair_query0582.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1206 pair0582
        1206 582 102 2 11 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1206 pair_query0582
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 9 24 30
        10 2 12 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1416 ordered_query1638
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 24 9 30
        108 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1431 ordered_query0633
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 9 24 21
        108 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2019 ordered_query1629
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 24 9 21
        10 2 24 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2034 ordered_query0624
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1206_0640 :
    rowColumnCheck integerGrams directData pair1206 640 = true := by
  apply row_decoded_column integerGrams directData pair1206 pair0640
    640 pair_query0640.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1206 pair0640
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1206 pair0640
      21 30 10 25 0
      0 0 0 0
      pair_query1206.permutations pair_query0640.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1206 pair0640
        1206 640 102 2 11 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1206 pair_query0640
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 10 25 30
        138 2 12 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1417 ordered_query1705
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 25 10 30
        236 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1432 ordered_query0700
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 10 25 21
        236 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2020 ordered_query1696
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 25 10 21
        138 2 24 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2035 ordered_query0691
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1206_0697 :
    rowColumnCheck integerGrams directData pair1206 697 = true := by
  apply row_decoded_column integerGrams directData pair1206 pair0697
    697 pair_query0697.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1206 pair0697
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1206 pair0697
      21 30 11 26 0
      0 0 0 0
      pair_query1206.permutations pair_query0697.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1206 pair0697
        1206 697 102 2 11 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1206 pair_query0697
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 11 26 30
        130 2 12 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1418 ordered_query1772
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 26 11 30
        228 3 17 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1433 ordered_query0767
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 11 26 21
        228 3 7 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2021 ordered_query1763
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 26 11 21
        130 2 24 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2036 ordered_query0758
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1206_0753 :
    rowColumnCheck integerGrams directData pair1206 753 = true := by
  apply row_decoded_column integerGrams directData pair1206 pair0753
    753 pair_query0753.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1206 pair0753
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1206 pair0753
      21 30 12 27 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query1206.permutations pair_query0753.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1206 pair0753
        1206 753 102 2 11 9 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query1206 pair_query0753
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 12 27 30
        6 2 18 21 28
        1 1 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1419 ordered_query1839
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 27 12 30
        96 2 26 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1434 ordered_query0834
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 12 27 21
        96 2 10 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2022 ordered_query1830
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 27 12 21
        6 2 24 9 28
        1 1 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query2037 ordered_query0825
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_1206_0971 :
    rowColumnCheck integerGrams directData pair1206 971 = true := by
  apply row_decoded_column integerGrams directData pair1206 pair0971
    971 pair_query0971.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1206 pair0971
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1206 pair0971
      21 30 16 35 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query1206.permutations pair_query0971.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1206 pair0971
        1206 971 102 2 11 10 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query1206 pair_query0971
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 35 30
        68 1 14 16 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1423 ordered_query2375
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0576 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 16 30
        34 1 25 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1442 ordered_query1102
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 16 35 21
        34 1 30 35 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2026 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 35 16 21
        68 1 6 4 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query2045 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0244 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_1206_1166 :
    rowColumnCheck integerGrams directData pair1206 1166 = true := by
  apply row_decoded_column integerGrams directData pair1206 pair1166
    1166 pair_query1166.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1206 pair1166
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1206 pair1166
      21 30 20 36 0
      0 0 0 0
      pair_query1206.permutations pair_query1166.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1206 pair1166
        1206 1166 102 2 11 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1206 pair_query1166
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 36 30
        64 1 24 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1427 ordered_query2442
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0976 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 20 30
        38 2 22 21 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1443 ordered_query1370
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 20 36 21
        38 2 24 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2030 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 36 20 21
        64 1 6 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2046 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0274 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1206_1206 :
    rowColumnCheck integerGrams directData pair1206 1206 = true := by
  apply row_decoded_column integerGrams directData pair1206 pair1206
    1206 pair_query1206.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1206 pair1206
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1206 pair1206
      21 30 21 30 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query1206.permutations pair_query1206.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1206 pair1206
        1206 1206 102 2 11 11 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query1206 pair_query1206
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 30 30
        0 0 21 30 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1428 ordered_query2040
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1437 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 21 30
        102 2 21 21 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1437 ordered_query1437
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 21 30 21
        102 2 24 24 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query2031 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 30 21 21
        0 0 30 21 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2040 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2031 (by decide +kernel))
  · exact scalar056_14

theorem coefficient_1206_1255 :
    rowColumnCheck integerGrams directData pair1206 1255 = true := by
  apply row_decoded_column integerGrams directData pair1206 pair1255
    1255 pair_query1255.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1206 pair1255
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1206 pair1255
      21 30 22 34 0
      0 0 0 0
      pair_query1206.permutations pair_query1255.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1206 pair1255
        1206 1255 102 2 11 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1206 pair_query1255
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 34 30
        4 1 24 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1429 ordered_query2308
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0976 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 34 22 30
        98 2 22 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1441 ordered_query1504
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 22 34 21
        98 2 24 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2032 ordered_query2299
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 34 22 21
        4 1 6 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2044 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0274 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1206_1956 :
    rowColumnCheck integerGrams directData pair1206 1956 = true := by
  apply row_decoded_column integerGrams directData pair1206 pair1956
    1956 pair_query1956.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1206 pair1956
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1206 pair1956
      21 30 42 45 0
      0 0 0 0
      pair_query1206.permutations pair_query1956.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1206 pair1956
        1206 1956 102 2 11 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1206 pair_query1956
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 42 45 30
        3 2 6 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1449 ordered_query3045
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 45 42 30
        101 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1452 ordered_query2844
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 42 45 21
        101 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2052 ordered_query3036
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 45 42 21
        3 2 9 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2055 ordered_query2835
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0267 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1206_2161 :
    rowColumnCheck integerGrams directData pair1206 2161 = true := by
  apply row_decoded_column integerGrams directData pair1206 pair2161
    2161 pair_query2161.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1206 pair2161
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1206 pair2161
      21 30 52 55 0
      0 0 0 0
      pair_query1206.permutations pair_query2161.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1206 pair2161
        1206 2161 102 2 11 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1206 pair_query2161
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 52 55 30
        19 2 6 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1459 ordered_query3715
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 55 52 30
        117 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1462 ordered_query3514
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 52 55 21
        117 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2062 ordered_query3706
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 55 52 21
        19 2 9 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2065 ordered_query3505
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0267 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1206_2266 :
    rowColumnCheck integerGrams directData pair1206 2266 = true := by
  apply row_decoded_column integerGrams directData pair1206 pair2266
    2266 pair_query2266.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1206 pair2266
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1206 pair2266
      21 30 62 65 0
      0 0 0 0
      pair_query1206.permutations pair_query2266.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1206 pair2266
        1206 2266 102 2 11 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1206 pair_query2266
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 62 65 30
        18 2 6 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1469 ordered_query4385
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 65 62 30
        116 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1472 ordered_query4184
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 62 65 21
        116 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2072 ordered_query4376
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 65 62 21
        18 2 9 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2075 ordered_query4175
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0267 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1207_0094 :
    rowColumnCheck integerGrams directData pair1207 94 = true := by
  apply row_decoded_column integerGrams directData pair1207 pair0094
    94 pair_query0094.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1207 pair0094
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1207 pair0094
      21 31 1 28 0
      0 0 0 0
      pair_query1207.permutations pair_query0094.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1207 pair0094
        1207 94 110 3 8 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1207 pair_query0094
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 1 28 31
        78 3 11 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1408 ordered_query1907
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 1 31
        32 1 35 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1435 ordered_query0098
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1401 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 1 28 21
        32 1 11 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2078 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0465 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 28 1 21
        78 3 16 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2105 ordered_query0088
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1207_0349 :
    rowColumnCheck integerGrams directData pair1207 349 = true := by
  apply row_decoded_column integerGrams directData pair1207 pair0349
    349 pair_query0349.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1207 pair0349
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1207 pair0349
      21 31 5 29 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1207.permutations pair_query0349.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1207 pair0349
        1207 349 110 3 8 5 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1207 pair_query0349
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 5 29 31
        74 3 12 15 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1412 ordered_query1974
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 5 31
        36 2 26 2 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1436 ordered_query0366
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0730 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 5 29 21
        36 2 11 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2082 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0331 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 29 5 21
        74 3 16 6 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2106 ordered_query0356
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1207_0524 :
    rowColumnCheck integerGrams directData pair1207 524 = true := by
  apply row_decoded_column integerGrams directData pair1207 pair0524
    524 pair_query0524.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1207 pair0524
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1207 pair0524
      21 31 8 24 0
      0 0 0 0
      pair_query1207.permutations pair_query0524.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1207 pair0524
        1207 524 110 3 8 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1207 pair_query0524
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 24 31
        2 1 15 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query1639
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0621 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 24 8 31
        108 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1431 ordered_query0567
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 8 24 21
        108 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2085 ordered_query1629
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 24 8 21
        2 1 31 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2101 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1245 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1207_0581 :
    rowColumnCheck integerGrams directData pair1207 581 = true := by
  apply row_decoded_column integerGrams directData pair1207 pair0581
    581 pair_query0581.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1207 pair0581
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1207 pair0581
      21 31 9 23 0
      0 0 0 0
      pair_query1207.permutations pair_query0581.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1207 pair0581
        1207 581 110 3 8 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1207 pair_query0581
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 9 23 31
        10 2 12 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1416 ordered_query1572
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 9 31
        100 2 25 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1430 ordered_query0634
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0702 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 9 23 21
        100 2 11 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2086 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0328 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 23 9 21
        10 2 25 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2100 ordered_query0624
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1207_0641 :
    rowColumnCheck integerGrams directData pair1207 641 = true := by
  apply row_decoded_column integerGrams directData pair1207 pair0641
    641 pair_query0641.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1207 pair0641
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1207 pair0641
      21 31 10 26 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1207.permutations pair_query0641.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1207 pair0641
        1207 641 110 3 8 3 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1207 pair_query0641
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 10 26 31
        138 2 12 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1417 ordered_query1773
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 26 10 31
        228 3 17 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1433 ordered_query0701
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 10 26 21
        228 3 10 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2087 ordered_query1763
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 26 10 21
        138 2 26 3 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2103 ordered_query0691
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1207_0696 :
    rowColumnCheck integerGrams directData pair1207 696 = true := by
  apply row_decoded_column integerGrams directData pair1207 pair0696
    696 pair_query0696.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1207 pair0696
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1207 pair0696
      21 31 11 25 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1207.permutations pair_query0696.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1207 pair0696
        1207 696 110 3 8 4 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1207 pair_query0696
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 11 25 31
        130 2 12 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1418 ordered_query1706
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 25 11 31
        236 3 17 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1432 ordered_query0768
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 11 25 21
        236 3 9 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2088 ordered_query1696
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 25 11 21
        130 2 27 3 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2102 ordered_query0758
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1207_0807 :
    rowColumnCheck integerGrams directData pair1207 807 = true := by
  apply row_decoded_column integerGrams directData pair1207 pair0807
    807 pair_query0807.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1207 pair0807
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1207 pair0807
      21 31 13 27 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1207.permutations pair_query0807.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1207 pair0807
        1207 807 110 3 8 6 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1207 pair_query0807
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 13 27 31
        14 3 12 15 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1420 ordered_query1840
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 27 13 31
        96 2 26 2 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1434 ordered_query0902
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0730 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 13 27 21
        96 2 11 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2090 ordered_query1830
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0331 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 27 13 21
        14 3 16 6 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2104 ordered_query0892
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1207_1021 :
    rowColumnCheck integerGrams directData pair1207 1021 = true := by
  apply row_decoded_column integerGrams directData pair1207 pair1021
    1021 pair_query1021.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1207 pair1021
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1207 pair1021
      21 31 17 35 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1207.permutations pair_query1021.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1207 pair1021
        1207 1021 110 3 8 7 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1207 pair_query1021
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 17 35 31
        76 2 11 13 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1424 ordered_query2376
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 17 31
        34 1 25 21 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1442 ordered_query1170
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 17 35 21
        34 1 31 35 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2094 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 35 17 21
        76 2 4 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2112 ordered_query1160
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0114 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1207_1207 :
    rowColumnCheck integerGrams directData pair1207 1207 = true := by
  apply row_decoded_column integerGrams directData pair1207 pair1207
    1207 pair_query1207.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1207 pair1207
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1207 pair1207
      21 31 21 31 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1207.permutations pair_query1207.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1207 pair1207
        1207 1207 110 3 8 8 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1207 pair_query1207
        holo_map110 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 31 31
        0 0 21 31 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query2108
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 31 21 31
        110 3 15 15 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1438 ordered_query1438
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 21 31 21
        110 3 16 16 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2098 ordered_query2098
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 31 21 21
        0 0 31 21 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2108 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2098 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1208_0159 :
    rowColumnCheck integerGrams directData pair1208 159 = true := by
  apply row_decoded_column integerGrams directData pair1208 pair0159
    159 pair_query0159.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1208 pair0159
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1208 pair0159
      21 32 2 28 0
      0 0 0 0
      pair_query1208.permutations pair_query0159.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1208 pair0159
        1208 159 238 3 8 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1208 pair_query0159
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 2 28 32
        206 3 11 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1409 ordered_query1908
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 2 32
        32 1 35 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1435 ordered_query0166
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 2 28 21
        32 1 12 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2146 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0505 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 28 2 21
        206 3 16 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2172 ordered_query0155
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1208_0410 :
    rowColumnCheck integerGrams directData pair1208 410 = true := by
  apply row_decoded_column integerGrams directData pair1208 pair0410
    410 pair_query0410.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1208 pair0410
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1208 pair0410
      21 32 6 29 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1208.permutations pair_query0410.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1208 pair0410
        1208 410 238 3 8 5 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1208 pair_query0410
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 6 29 32
        202 3 12 15 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1413 ordered_query1975
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 6 32
        36 2 26 3 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1436 ordered_query0434
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 6 29 21
        36 2 12 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2150 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 29 6 21
        202 3 16 6 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2173 ordered_query0423
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1208_0525 :
    rowColumnCheck integerGrams directData pair1208 525 = true := by
  apply row_decoded_column integerGrams directData pair1208 pair0525
    525 pair_query0525.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1208 pair0525
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1208 pair0525
      21 32 8 25 0
      0 0 0 0
      pair_query1208.permutations pair_query0525.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1208 pair0525
        1208 525 238 3 8 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1208 pair_query0525
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 25 32
        2 1 15 22 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query1707
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0622 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 25 8 32
        236 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1432 ordered_query0568
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 8 25 21
        236 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2152 ordered_query1696
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 25 8 21
        2 1 32 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2169 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1285 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1208_0584 :
    rowColumnCheck integerGrams directData pair1208 584 = true := by
  apply row_decoded_column integerGrams directData pair1208 pair0584
    584 pair_query0584.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1208 pair0584
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1208 pair0584
      21 32 9 26 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1208.permutations pair_query0584.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1208 pair0584
        1208 584 238 3 8 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1208 pair_query0584
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 9 26 32
        10 2 12 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1416 ordered_query1774
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 26 9 32
        228 3 17 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1433 ordered_query0635
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 9 26 21
        228 3 9 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2153 ordered_query1763
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 26 9 21
        10 2 26 3 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2170 ordered_query0624
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1208_0638 :
    rowColumnCheck integerGrams directData pair1208 638 = true := by
  apply row_decoded_column integerGrams directData pair1208 pair0638
    638 pair_query0638.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1208 pair0638
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1208 pair0638
      21 32 10 23 0
      0 0 0 0
      pair_query1208.permutations pair_query0638.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1208 pair0638
        1208 638 238 3 8 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1208 pair_query0638
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 10 23 32
        138 2 12 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1417 ordered_query1573
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 10 32
        100 2 25 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1430 ordered_query0702
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 10 23 21
        100 2 12 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2154 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 23 10 21
        138 2 25 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2167 ordered_query0691
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1208_0695 :
    rowColumnCheck integerGrams directData pair1208 695 = true := by
  apply row_decoded_column integerGrams directData pair1208 pair0695
    695 pair_query0695.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1208 pair0695
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1208 pair0695
      21 32 11 24 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1208.permutations pair_query0695.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1208 pair0695
        1208 695 238 3 8 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1208 pair_query0695
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 11 24 32
        130 2 12 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1418 ordered_query1640
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 24 11 32
        108 3 17 4 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1431 ordered_query0769
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 11 24 21
        108 3 9 14 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2155 ordered_query1629
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 24 11 21
        130 2 26 3 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2168 ordered_query0758
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1208_0860 :
    rowColumnCheck integerGrams directData pair1208 860 = true := by
  apply row_decoded_column integerGrams directData pair1208 pair0860
    860 pair_query0860.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1208 pair0860
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1208 pair0860
      21 32 14 27 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1208.permutations pair_query0860.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1208 pair0860
        1208 860 238 3 8 6 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1208 pair_query0860
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 14 27 32
        142 3 12 15 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1421 ordered_query1841
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 27 14 32
        96 2 26 3 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1434 ordered_query0970
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 14 27 21
        96 2 12 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2158 ordered_query1830
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 27 14 21
        142 3 16 6 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2171 ordered_query0959
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1208_1070 :
    rowColumnCheck integerGrams directData pair1208 1070 = true := by
  apply row_decoded_column integerGrams directData pair1208 pair1070
    1070 pair_query1070.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1208 pair1070
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1208 pair1070
      21 32 18 35 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1208.permutations pair_query1070.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1208 pair1070
        1208 1070 238 3 8 7 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1208 pair_query1070
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 18 35 32
        204 2 11 13 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1425 ordered_query2377
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 18 32
        34 1 25 22 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1442 ordered_query1238
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 18 35 21
        34 1 32 35 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2162 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 35 18 21
        204 2 4 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2179 ordered_query1227
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0114 (by decide +kernel))
  · exact scalar056_07

theorem coefficient_1208_1208 :
    rowColumnCheck integerGrams directData pair1208 1208 = true := by
  apply row_decoded_column integerGrams directData pair1208 pair1208
    1208 pair_query1208.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1208 pair1208
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1208 pair1208
      21 32 21 32 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1208.permutations pair_query1208.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1208 pair1208
        1208 1208 238 3 8 8 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1208 pair_query1208
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 32 32
        0 0 21 32 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query2176
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 32 21 32
        238 3 15 15 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1439 ordered_query1439
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 21 32 21
        238 3 16 16 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2165 ordered_query2165
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 32 21 21
        0 0 32 21 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2176 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2165 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1209_0223 :
    rowColumnCheck integerGrams directData pair1209 223 = true := by
  apply row_decoded_column integerGrams directData pair1209 pair0223
    223 pair_query0223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1209 pair0223
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1209 pair0223
      21 33 3 28 0
      0 0 0 0
      pair_query1209.permutations pair_query0223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1209 pair0223
        1209 223 230 3 8 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1209 pair_query0223
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 3 28 33
        198 3 11 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1410 ordered_query1909
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0213 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 3 33
        32 1 35 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1435 ordered_query0234
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1403 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 3 28 21
        32 1 13 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2214 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0545 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 28 3 21
        198 3 16 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2239 ordered_query0222
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0288 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1209_0470 :
    rowColumnCheck integerGrams directData pair1209 470 = true := by
  apply row_decoded_column integerGrams directData pair1209 pair0470
    470 pair_query0470.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1209 pair0470
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1209 pair0470
      21 33 7 29 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1209.permutations pair_query0470.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1209 pair0470
        1209 470 230 3 8 5 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1209 pair_query0470
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 7 29 33
        194 3 12 15 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1414 ordered_query1976
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 7 33
        36 2 26 4 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1436 ordered_query0502
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0732 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 7 29 21
        36 2 13 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2218 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 29 7 21
        194 3 16 6 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2240 ordered_query0490
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1209_0526 :
    rowColumnCheck integerGrams directData pair1209 526 = true := by
  apply row_decoded_column integerGrams directData pair1209 pair0526
    526 pair_query0526.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1209 pair0526
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1209 pair0526
      21 33 8 26 0
      0 0 0 0
      pair_query1209.permutations pair_query0526.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1209 pair0526
        1209 526 230 3 8 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1209 pair_query0526
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 26 33
        2 1 15 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query1775
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0623 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 26 8 33
        228 3 17 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1433 ordered_query0569
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 8 26 21
        228 3 8 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2219 ordered_query1763
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 26 8 21
        2 1 33 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2237 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1325 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1209_0583 :
    rowColumnCheck integerGrams directData pair1209 583 = true := by
  apply row_decoded_column integerGrams directData pair1209 pair0583
    583 pair_query0583.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1209 pair0583
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1209 pair0583
      21 33 9 25 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1209.permutations pair_query0583.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1209 pair0583
        1209 583 230 3 8 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1209 pair_query0583
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 9 25 33
        10 2 12 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1416 ordered_query1708
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 25 9 33
        236 3 17 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1432 ordered_query0636
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 9 25 21
        236 3 10 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2220 ordered_query1696
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 25 9 21
        10 2 27 3 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2236 ordered_query0624
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1209_0639 :
    rowColumnCheck integerGrams directData pair1209 639 = true := by
  apply row_decoded_column integerGrams directData pair1209 pair0639
    639 pair_query0639.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1209 pair0639
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1209 pair0639
      21 33 10 24 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1209.permutations pair_query0639.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1209 pair0639
        1209 639 230 3 8 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1209 pair_query0639
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 10 24 33
        138 2 12 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1417 ordered_query1641
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 24 10 33
        108 3 17 3 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1431 ordered_query0703
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 10 24 21
        108 3 10 14 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2221 ordered_query1629
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 24 10 21
        138 2 27 3 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2235 ordered_query0691
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0759 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1209_0694 :
    rowColumnCheck integerGrams directData pair1209 694 = true := by
  apply row_decoded_column integerGrams directData pair1209 pair0694
    694 pair_query0694.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1209 pair0694
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1209 pair0694
      21 33 11 23 0
      0 0 0 0
      pair_query1209.permutations pair_query0694.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1209 pair0694
        1209 694 230 3 8 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1209 pair_query0694
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 11 23 33
        130 2 12 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1418 ordered_query1574
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 11 33
        100 2 25 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1430 ordered_query0770
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0704 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 11 23 21
        100 2 13 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2222 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 23 11 21
        130 2 25 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2234 ordered_query0758
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1209_0912 :
    rowColumnCheck integerGrams directData pair1209 912 = true := by
  apply row_decoded_column integerGrams directData pair1209 pair0912
    912 pair_query0912.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1209 pair0912
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1209 pair0912
      21 33 15 27 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1209.permutations pair_query0912.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1209 pair0912
        1209 912 230 3 8 6 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1209 pair_query0912
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 15 27 33
        134 3 12 15 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1422 ordered_query1842
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 27 15 33
        96 2 26 4 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1434 ordered_query1038
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0732 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 15 27 21
        96 2 13 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2226 ordered_query1830
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 27 15 21
        134 3 16 6 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2238 ordered_query1026
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0294 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1209_1118 :
    rowColumnCheck integerGrams directData pair1209 1118 = true := by
  apply row_decoded_column integerGrams directData pair1209 pair1118
    1118 pair_query1118.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1209 pair1118
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (9364787608797905409387662400 + (16493713984452837397192752825 + (16493713984452837397192752825 + 9364787608797905409387662400))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1209 pair1118
      21 33 19 35 (-147178812726996483213160830450)
      9364787608797905409387662400 16493713984452837397192752825 16493713984452837397192752825 9364787608797905409387662400
      pair_query1209.permutations pair_query1118.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1209 pair1118
        1209 1118 230 3 8 7 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1209 pair_query1118
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 19 35 33
        196 2 11 13 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1426 ordered_query2378
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0321 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 19 33
        34 1 25 23 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1442 ordered_query1306
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 19 35 21
        34 1 33 35 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2230 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 35 19 21
        196 2 4 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2246 ordered_query1294
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0114 (by decide +kernel))
  · exact scalar056_07

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1209_1209 :
    rowColumnCheck integerGrams directData pair1209 1209 = true := by
  apply row_decoded_column integerGrams directData pair1209 pair1209
    1209 pair_query1209.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1209 pair1209
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1209 pair1209
      21 33 21 33 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1209.permutations pair_query1209.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1209 pair1209
        1209 1209 230 3 8 8 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1209 pair_query1209
        holo_map230 holo_dim3 holo_nums3
        entry_holo3_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 33 33
        0 0 21 33 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query2244
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1440 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 33 21 33
        230 3 15 15 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1440 ordered_query1440
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 21 33 21
        230 3 16 16 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2232 ordered_query2232
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 33 21 21
        0 0 33 21 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2244 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2232 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1210_0029 :
    rowColumnCheck integerGrams directData pair1210 29 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair0029
    29 pair_query0029.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair0029
    23865452385123749400000000000 0 (-4)
    (43959003320686355992444273920 + (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair0029
      21 34 0 29 43959003320686355992444273920
      12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520
      pair_query1210.permutations pair_query0029.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair0029
        1210 29 98 2 12 0 14
        1 1 43959003320686355992444273920 43959003320686355992444273920
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query0029
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 29 34
        70 2 17 23 28
        1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1407 ordered_query1977
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 0 34
        36 2 26 0 28
        (-1) 1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1436 ordered_query0034
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0728 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 0 29 21
        36 2 17 23 28
        1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query2278 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 29 0 21
        70 2 26 0 28
        (-1) 1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query2307 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0728 (by decide +kernel))
  · exact scalar056_04

theorem coefficient_1210_0286 :
    rowColumnCheck integerGrams directData pair1210 286 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair0286
    286 pair_query0286.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair0286
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair0286
      21 34 4 28 0
      0 0 0 0
      pair_query1210.permutations pair_query0286.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair0286
        1210 286 98 2 12 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query0286
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 4 28 34
        66 2 18 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1411 ordered_query1910
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 4 34
        32 1 35 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1435 ordered_query0302
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1404 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 4 28 21
        32 1 14 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2282 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0585 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 28 4 21
        66 2 27 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2306 ordered_query0289
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0765 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1210_0527 :
    rowColumnCheck integerGrams directData pair1210 527 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair0527
    527 pair_query0527.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair0527
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair0527
      21 34 8 27 0
      0 0 0 0
      pair_query1210.permutations pair_query0527.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair0527
        1210 527 98 2 12 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query0527
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 27 34
        2 1 15 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query1843
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0624 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 27 8 34
        96 2 26 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1434 ordered_query0570
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0736 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 8 27 21
        96 2 19 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2286 ordered_query1830
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 27 8 21
        2 1 34 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2305 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1365 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1210_0749 :
    rowColumnCheck integerGrams directData pair1210 749 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair0749
    749 pair_query0749.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair0749
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair0749
      21 34 12 23 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query1210.permutations pair_query0749.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair0749
        1210 749 98 2 12 1 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query0749
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 12 23 34
        6 2 18 20 28
        1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1419 ordered_query1575
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 12 34
        100 2 25 9 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1430 ordered_query0838
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 12 23 21
        100 2 18 20 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2290 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 23 12 21
        6 2 25 9 28
        1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2301 ordered_query0825
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_1210_0804 :
    rowColumnCheck integerGrams directData pair1210 804 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair0804
    804 pair_query0804.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair0804
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair0804
      21 34 13 24 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1210.permutations pair_query0804.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair0804
        1210 804 98 2 12 2 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query0804
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 13 24 34
        14 3 12 14 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1420 ordered_query1642
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 24 13 34
        108 3 17 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1431 ordered_query0905
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 13 24 21
        108 3 12 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2291 ordered_query1629
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 24 13 21
        14 3 17 6 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2302 ordered_query0892
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1210_0858 :
    rowColumnCheck integerGrams directData pair1210 858 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair0858
    858 pair_query0858.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair0858
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair0858
      21 34 14 25 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1210.permutations pair_query0858.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair0858
        1210 858 98 2 12 3 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query0858
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 14 25 34
        142 3 12 14 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1421 ordered_query1709
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 25 14 34
        236 3 17 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1432 ordered_query0972
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 14 25 21
        236 3 12 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2292 ordered_query1696
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 25 14 21
        142 3 17 6 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2303 ordered_query0959
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1210_0911 :
    rowColumnCheck integerGrams directData pair1210 911 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair0911
    911 pair_query0911.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair0911
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair0911
      21 34 15 26 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1210.permutations pair_query0911.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair0911
        1210 911 98 2 12 4 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query0911
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 15 26 34
        134 3 12 14 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1422 ordered_query1776
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 26 15 34
        228 3 17 6 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1433 ordered_query1039
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 15 26 21
        228 3 12 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2293 ordered_query1763
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 26 15 21
        134 3 17 6 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2304 ordered_query1026
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1210_0972 :
    rowColumnCheck integerGrams directData pair1210 972 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair0972
    972 pair_query0972.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair0972
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair0972
      21 34 16 36 0
      0 0 0 0
      pair_query1210.permutations pair_query0972.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair0972
        1210 972 98 2 12 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query0972
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 36 34
        68 1 14 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1423 ordered_query2446
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 16 34
        38 2 22 20 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1443 ordered_query1106
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 16 36 21
        38 2 25 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2294 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 36 16 21
        68 1 26 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2314 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1044 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1210_1165 :
    rowColumnCheck integerGrams directData pair1210 1165 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair1165
    1165 pair_query1165.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair1165
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair1165
      21 34 20 35 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query1210.permutations pair_query1165.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair1165
        1210 1165 98 2 12 13 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query1165
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 35 34
        64 1 24 26 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1427 ordered_query2379
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0986 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 20 34
        34 1 25 24 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1442 ordered_query1374
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 20 35 21
        34 1 34 35 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2298 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1395 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 35 20 21
        64 1 36 34 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2313 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1474 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_1210_1210 :
    rowColumnCheck integerGrams directData pair1210 1210 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair1210
    1210 pair_query1210.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair1210
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair1210
      21 34 21 34 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1210.permutations pair_query1210.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair1210
        1210 1210 98 2 12 12 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query1210
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 34 34
        0 0 21 34 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query2312
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 34 21 34
        98 2 22 22 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1441 ordered_query1441
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 21 34 21
        98 2 27 27 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query2299 ordered_query2299
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 34 21 21
        0 0 34 21 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query2312 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2299 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_1210_1251 :
    rowColumnCheck integerGrams directData pair1210 1251 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair1251
    1251 pair_query1251.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair1251
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair1251
      21 34 22 30 0
      0 0 0 0
      pair_query1210.permutations pair_query1251.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair1251
        1210 1251 98 2 12 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query1251
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 30 34
        4 1 24 6 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1429 ordered_query2044
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0966 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 22 34
        102 2 21 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1437 ordered_query1508
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 22 30 21
        102 2 26 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2300 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 30 22 21
        4 1 16 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2308 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0674 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1210_1980 :
    rowColumnCheck integerGrams directData pair1210 1980 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair1980
    1980 pair_query1980.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair1980
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair1980
      21 34 43 45 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1210.permutations pair_query1980.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair1980
        1210 1980 98 2 12 5 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query1980
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 43 45 34
        7 3 3 12 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1450 ordered_query3049
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 45 43 34
        101 3 6 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1452 ordered_query2915
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 43 45 21
        101 3 3 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2321 ordered_query3036
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 45 43 21
        7 3 6 10 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2323 ordered_query2902
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1210_2175 :
    rowColumnCheck integerGrams directData pair1210 2175 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair2175
    2175 pair_query2175.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair2175
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair2175
      21 34 53 55 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1210.permutations pair_query2175.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair2175
        1210 2175 98 2 12 6 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query2175
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 53 55 34
        23 3 3 12 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1460 ordered_query3719
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 55 53 34
        117 3 6 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1462 ordered_query3585
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 53 55 21
        117 3 3 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2331 ordered_query3706
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 55 53 21
        23 3 6 10 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2333 ordered_query3572
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1210_2270 :
    rowColumnCheck integerGrams directData pair1210 2270 = true := by
  apply row_decoded_column integerGrams directData pair1210 pair2270
    2270 pair_query2270.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1210 pair2270
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1210 pair2270
      21 34 63 65 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1210.permutations pair_query2270.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1210 pair2270
        1210 2270 98 2 12 7 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1210 pair_query2270
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 63 65 34
        22 3 3 12 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1470 ordered_query4389
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 65 63 34
        116 3 6 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1472 ordered_query4255
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 63 65 21
        116 3 3 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2341 ordered_query4376
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 65 63 21
        22 3 6 10 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2343 ordered_query4242
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1211_0023 :
    rowColumnCheck integerGrams directData pair1211 23 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair0023
    23 pair_query0023.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair0023
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair0023
      21 35 0 23 0
      0 0 0 0
      pair_query1211.permutations pair_query0023.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair0023
        1211 23 34 1 15 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query0023
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 23 35
        70 2 17 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1407 ordered_query1576
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 0 35
        100 2 25 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1430 ordered_query0035
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0700 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 0 23 21
        100 2 17 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2345 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 23 0 21
        70 2 25 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2368 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0700 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1211_0090 :
    rowColumnCheck integerGrams directData pair1211 90 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair0090
    90 pair_query0090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair0090
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair0090
      21 35 1 24 0
      0 0 0 0
      pair_query1211.permutations pair_query0090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair0090
        1211 90 34 1 15 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query0090
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 1 24 35
        78 3 11 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1408 ordered_query1643
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 24 1 35
        108 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1431 ordered_query0102
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 1 24 21
        108 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2346 ordered_query1629
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 24 1 21
        78 3 17 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2369 ordered_query0088
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1211_0156 :
    rowColumnCheck integerGrams directData pair1211 156 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair0156
    156 pair_query0156.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair0156
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair0156
      21 35 2 25 0
      0 0 0 0
      pair_query1211.permutations pair_query0156.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair0156
        1211 156 34 1 15 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query0156
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 2 25 35
        206 3 11 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1409 ordered_query1710
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 25 2 35
        236 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1432 ordered_query0169
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 2 25 21
        236 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2347 ordered_query1696
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 25 2 21
        206 3 17 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2370 ordered_query0155
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1211_0221 :
    rowColumnCheck integerGrams directData pair1211 221 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair0221
    221 pair_query0221.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair0221
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair0221
      21 35 3 26 0
      0 0 0 0
      pair_query1211.permutations pair_query0221.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair0221
        1211 221 34 1 15 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query0221
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 3 26 35
        198 3 11 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1410 ordered_query1777
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 26 3 35
        228 3 17 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1433 ordered_query0236
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 3 26 21
        228 3 11 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2348 ordered_query1763
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 26 3 21
        198 3 17 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2371 ordered_query0222
        mixed_map198 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0306 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1211_0285 :
    rowColumnCheck integerGrams directData pair1211 285 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair0285
    285 pair_query0285.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair0285
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair0285
      21 35 4 27 0
      0 0 0 0
      pair_query1211.permutations pair_query0285.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair0285
        1211 285 34 1 15 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query0285
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 4 27 35
        66 2 18 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1411 ordered_query1844
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 27 4 35
        96 2 26 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1434 ordered_query0303
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 4 27 21
        96 2 18 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2349 ordered_query1830
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 27 4 21
        66 2 26 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2372 ordered_query0289
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1211_0528 :
    rowColumnCheck integerGrams directData pair1211 528 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair0528
    528 pair_query0528.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair0528
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair0528
      21 35 8 28 0
      0 0 0 0
      pair_query1211.permutations pair_query0528.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair0528
        1211 528 34 1 15 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query0528
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 28 35
        2 1 15 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query1911
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 8 35
        32 1 35 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1435 ordered_query0571
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1405 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 8 28 21
        32 1 15 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2353 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 28 8 21
        2 1 35 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2373 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1405 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1211_0755 :
    rowColumnCheck integerGrams directData pair1211 755 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair0755
    755 pair_query0755.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair0755
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair0755
      21 35 12 29 0
      0 0 0 0
      pair_query1211.permutations pair_query0755.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair0755
        1211 755 34 1 15 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query0755
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 12 29 35
        6 2 18 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1419 ordered_query1978
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 12 35
        36 2 26 9 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1436 ordered_query0839
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 12 29 21
        36 2 18 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2357 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 29 12 21
        6 2 26 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2374 ordered_query0825
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1211_0966 :
    rowColumnCheck integerGrams directData pair1211 966 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair0966
    966 pair_query0966.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair0966
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair0966
      21 35 16 30 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query1211.permutations pair_query0966.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair0966
        1211 966 34 1 15 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query0966
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 30 35
        68 1 14 6 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query1423 ordered_query2045
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0566 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 16 35
        102 2 21 20 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query1437 ordered_query1107
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 16 30 21
        102 2 25 24 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query2361 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 30 16 21
        68 1 16 4 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query2375 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0644 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_1211_1017 :
    rowColumnCheck integerGrams directData pair1211 1017 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair1017
    1017 pair_query1017.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair1017
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair1017
      21 35 17 31 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1211.permutations pair_query1017.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair1017
        1211 1017 34 1 15 11 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query1017
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 17 31 35
        76 2 11 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1424 ordered_query2112
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 31 17 35
        110 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1438 ordered_query1174
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 17 31 21
        110 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2362 ordered_query2098
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 31 17 21
        76 2 13 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2376 ordered_query1160
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0366 (by decide +kernel))
  · exact scalar065_12

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1211_1067 :
    rowColumnCheck integerGrams directData pair1211 1067 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair1067
    1067 pair_query1067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair1067
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair1067
      21 35 18 32 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1211.permutations pair_query1067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair1067
        1211 1067 34 1 15 12 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query1067
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 18 32 35
        204 2 11 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1425 ordered_query2179
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 32 18 35
        238 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1439 ordered_query1241
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 18 32 21
        238 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2363 ordered_query2165
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 32 18 21
        204 2 13 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2377 ordered_query1227
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0366 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1211_1116 :
    rowColumnCheck integerGrams directData pair1211 1116 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair1116
    1116 pair_query1116.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair1116
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair1116
      21 35 19 33 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1211.permutations pair_query1116.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair1116
        1211 1116 34 1 15 13 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query1116
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 19 33 35
        196 2 11 4 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1426 ordered_query2246
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 33 19 35
        230 3 15 14 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1440 ordered_query1308
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 19 33 21
        230 3 17 16 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2364 ordered_query2232
        mixed_map230 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 33 19 21
        196 2 13 2 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2378 ordered_query1294
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0366 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1211_1164 :
    rowColumnCheck integerGrams directData pair1211 1164 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair1164
    1164 pair_query1164.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair1164
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair1164
      21 35 20 34 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1211.permutations pair_query1164.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair1164
        1211 1164 34 1 15 14 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query1164
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 34 35
        64 1 24 36 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1427 ordered_query2313
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0996 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 34 20 35
        98 2 22 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1441 ordered_query1375
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 20 34 21
        98 2 26 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query2365 ordered_query2299
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 34 20 21
        64 1 26 34 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query2379 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1074 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1211_1211 :
    rowColumnCheck integerGrams directData pair1211 1211 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair1211
    1211 pair_query1211.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair1211
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair1211
      21 35 21 35 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query1211.permutations pair_query1211.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair1211
        1211 1211 34 1 15 15 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query1211
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 35 35
        0 0 21 35 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query2380
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 21 35
        34 1 25 25 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query1442 ordered_query1442
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 21 35 21
        34 1 35 35 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query2366 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 35 21 21
        0 0 35 21 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query2380 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2366 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_1211_1257 :
    rowColumnCheck integerGrams directData pair1211 1257 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair1257
    1257 pair_query1257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair1257
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair1257
      21 35 22 36 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query1211.permutations pair_query1257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair1257
        1211 1257 34 1 15 16 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query1257
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 36 35
        4 1 24 36 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query1429 ordered_query2447
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0996 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 22 35
        38 2 22 23 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query1443 ordered_query1509
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 22 36 21
        38 2 26 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query2367 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 36 22 21
        4 1 26 34 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query2381 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1074 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_1211_1821 :
    rowColumnCheck integerGrams directData pair1211 1821 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair1821
    1821 pair_query1821.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair1821
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair1821
      21 35 37 45 0
      0 0 0 0
      pair_query1211.permutations pair_query1821.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair1821
        1211 1821 34 1 15 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query1821
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 37 45 35
        71 3 2 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1444 ordered_query3050
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 45 37 35
        101 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1452 ordered_query2514
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 37 45 21
        101 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2382 ordered_query3036
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 45 37 21
        71 3 6 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2390 ordered_query2500
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1211_2004 :
    rowColumnCheck integerGrams directData pair1211 2004 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair2004
    2004 pair_query2004.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair2004
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair2004
      21 35 44 46 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1211.permutations pair_query2004.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair2004
        1211 2004 34 1 15 17 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query2004
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 44 46 35
        69 2 5 16 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1451 ordered_query3117
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 46 44 35
        103 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1453 ordered_query2983
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 44 46 21
        103 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2389 ordered_query3103
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 46 44 21
        69 2 7 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2391 ordered_query2969
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0210 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1211_2076 :
    rowColumnCheck integerGrams directData pair1211 2076 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair2076
    2076 pair_query2076.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair2076
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair2076
      21 35 47 55 0
      0 0 0 0
      pair_query1211.permutations pair_query2076.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair2076
        1211 2076 34 1 15 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query2076
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 47 55 35
        87 3 2 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1454 ordered_query3720
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 55 47 35
        117 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1462 ordered_query3184
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 47 55 21
        117 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2392 ordered_query3706
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 55 47 21
        87 3 6 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2400 ordered_query3170
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1211_2189 :
    rowColumnCheck integerGrams directData pair1211 2189 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair2189
    2189 pair_query2189.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair2189
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair2189
      21 35 54 56 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1211.permutations pair_query2189.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair2189
        1211 2189 34 1 15 18 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query2189
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 54 56 35
        85 2 5 16 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1461 ordered_query3787
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 56 54 35
        119 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1463 ordered_query3653
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 54 56 21
        119 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2399 ordered_query3773
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 56 54 21
        85 2 7 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2401 ordered_query3639
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0210 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1211_2231 :
    rowColumnCheck integerGrams directData pair1211 2231 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair2231
    2231 pair_query2231.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair2231
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair2231
      21 35 57 65 0
      0 0 0 0
      pair_query1211.permutations pair_query2231.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair2231
        1211 2231 34 1 15 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query2231
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 57 65 35
        86 3 2 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1464 ordered_query4390
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 65 57 35
        116 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1472 ordered_query3854
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 57 65 21
        116 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2402 ordered_query4376
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 65 57 21
        86 3 6 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2410 ordered_query3840
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1211_2274 :
    rowColumnCheck integerGrams directData pair1211 2274 = true := by
  apply row_decoded_column integerGrams directData pair1211 pair2274
    2274 pair_query2274.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1211 pair2274
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1211 pair2274
      21 35 64 66 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query1211.permutations pair_query2274.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1211 pair2274
        1211 2274 34 1 15 19 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query1211 pair_query2274
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 64 66 35
        84 2 5 16 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1471 ordered_query4457
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 66 64 35
        118 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query1473 ordered_query4323
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 64 66 21
        118 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query2409 ordered_query4443
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 66 64 21
        84 2 7 14 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query2411 ordered_query4309
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0210 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_1212_0027 :
    rowColumnCheck integerGrams directData pair1212 27 = true := by
  apply row_decoded_column integerGrams directData pair1212 pair0027
    27 pair_query0027.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair0027
    23865452385123749400000000000 0 4
    ((-43959003320686355992444273920) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1212 pair0027
      21 36 0 27 (-43959003320686355992444273920)
      (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520)
      pair_query1212.permutations pair_query0027.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1212 pair0027
        1212 27 38 2 12 0 14
        (-1) 1 43959003320686355992444273920 (-43959003320686355992444273920)
        _ _ IntegerQuarticData.holo2 pair_query1212 pair_query0027
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 27 36
        70 2 17 22 28
        1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query1407 ordered_query1845
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 27 0 36
        96 2 26 0 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query1434 ordered_query0036
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0728 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 0 27 21
        96 2 17 23 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query2412 ordered_query1830
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 27 0 21
        70 2 27 0 28
        (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query2439 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0756 (by decide +kernel))
  · exact scalar056_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1212_0281 :
    rowColumnCheck integerGrams directData pair1212 281 = true := by
  apply row_decoded_column integerGrams directData pair1212 pair0281
    281 pair_query0281.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair0281
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1212 pair0281
      21 36 4 23 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query1212.permutations pair_query0281.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1212 pair0281
        1212 281 38 2 12 1 14
        (-1) 1 48757056057902854962638029692 (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query1212 pair_query0281
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 4 23 36
        66 2 18 20 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1411 ordered_query1577
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 4 36
        100 2 25 8 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1430 ordered_query0304
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0708 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 4 23 21
        100 2 19 20 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2416 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 23 4 21
        66 2 25 9 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2435 ordered_query0289
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_1212_0344 :
    rowColumnCheck integerGrams directData pair1212 344 = true := by
  apply row_decoded_column integerGrams directData pair1212 pair0344
    344 pair_query0344.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair0344
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1212 pair0344
      21 36 5 24 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1212.permutations pair_query0344.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1212 pair0344
        1212 344 38 2 12 2 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1212 pair_query0344
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 5 24 36
        74 3 12 14 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1412 ordered_query1644
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 24 5 36
        108 3 17 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1431 ordered_query0371
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 5 24 21
        108 3 13 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2417 ordered_query1629
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 24 5 21
        74 3 17 6 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2436 ordered_query0356
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1212_0406 :
    rowColumnCheck integerGrams directData pair1212 406 = true := by
  apply row_decoded_column integerGrams directData pair1212 pair0406
    406 pair_query0406.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair0406
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1212 pair0406
      21 36 6 25 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1212.permutations pair_query0406.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1212 pair0406
        1212 406 38 2 12 3 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1212 pair_query0406
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 6 25 36
        202 3 12 14 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1413 ordered_query1711
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 25 6 36
        236 3 17 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1432 ordered_query0438
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 6 25 21
        236 3 13 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2418 ordered_query1696
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 25 6 21
        202 3 17 6 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2437 ordered_query0423
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1212_0467 :
    rowColumnCheck integerGrams directData pair1212 467 = true := by
  apply row_decoded_column integerGrams directData pair1212 pair0467
    467 pair_query0467.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair0467
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1212 pair0467
      21 36 7 26 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1212.permutations pair_query0467.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1212 pair0467
        1212 467 38 2 12 4 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1212 pair_query0467
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 7 26 36
        194 3 12 14 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1414 ordered_query1778
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 26 7 36
        228 3 17 5 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1433 ordered_query0505
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 7 26 21
        228 3 13 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2419 ordered_query1763
        mixed_map228 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 26 7 21
        194 3 17 6 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2438 ordered_query0490
        mixed_map194 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0312 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1212_0529 :
    rowColumnCheck integerGrams directData pair1212 529 = true := by
  apply row_decoded_column integerGrams directData pair1212 pair0529
    529 pair_query0529.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair0529
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1212 pair0529
      21 36 8 29 0
      0 0 0 0
      pair_query1212.permutations pair_query0529.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1212 pair0529
        1212 529 38 2 12 8 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1212 pair_query0529
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 29 36
        2 1 15 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query1979
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0626 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 8 36
        36 2 26 8 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1436 ordered_query0572
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0736 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 8 29 21
        36 2 19 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2420 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 29 8 21
        2 1 36 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2441 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1445 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1212_0754 :
    rowColumnCheck integerGrams directData pair1212 754 = true := by
  apply row_decoded_column integerGrams directData pair1212 pair0754
    754 pair_query0754.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair0754
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1212 pair0754
      21 36 12 28 0
      0 0 0 0
      pair_query1212.permutations pair_query0754.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1212 pair0754
        1212 754 38 2 12 9 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1212 pair_query0754
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 12 28 36
        6 2 18 22 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1419 ordered_query1912
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 12 36
        32 1 35 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1435 ordered_query0840
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 12 28 21
        32 1 16 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2424 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 28 12 21
        6 2 27 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2440 ordered_query0825
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0765 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1212_0970 :
    rowColumnCheck integerGrams directData pair1212 970 = true := by
  apply row_decoded_column integerGrams directData pair1212 pair0970
    970 pair_query0970.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair0970
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1212 pair0970
      21 36 16 34 0
      0 0 0 0
      pair_query1212.permutations pair_query0970.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1212 pair0970
        1212 970 38 2 12 10 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1212 pair_query0970
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 34 36
        68 1 14 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1423 ordered_query2314
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0586 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 34 16 36
        98 2 22 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1441 ordered_query1108
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 16 34 21
        98 2 25 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2428 ordered_query2299
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 34 16 21
        68 1 36 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2446 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1444 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1212_1160 :
    rowColumnCheck integerGrams directData pair1212 1160 = true := by
  apply row_decoded_column integerGrams directData pair1212 pair1160
    1160 pair_query1160.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair1160
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1212 pair1160
      21 36 20 30 0
      0 0 0 0
      pair_query1212.permutations pair_query1160.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1212 pair1160
        1212 1160 38 2 12 11 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1212 pair_query1160
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 30 36
        64 1 24 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1427 ordered_query2046
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0966 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 20 36
        102 2 21 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1437 ordered_query1376
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 20 30 21
        102 2 27 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2432 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 30 20 21
        64 1 16 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2442 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0674 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1212_1212 :
    rowColumnCheck integerGrams directData pair1212 1212 = true := by
  apply row_decoded_column integerGrams directData pair1212 pair1212
    1212 pair_query1212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair1212
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1212 pair1212
      21 36 21 36 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query1212.permutations pair_query1212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1212 pair1212
        1212 1212 38 2 12 12 14
        (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query1212 pair_query1212
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 36 36
        0 0 21 36 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query2448
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 21 36
        38 2 22 22 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1443 ordered_query1443
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 21 36 21
        38 2 27 27 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query2433 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 36 21 21
        0 0 36 21 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query2448 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2433 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_1212_1256 :
    rowColumnCheck integerGrams directData pair1212 1256 = true := by
  apply row_decoded_column integerGrams directData pair1212 pair1256
    1256 pair_query1256.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair1256
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1212 pair1256
      21 36 22 35 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query1212.permutations pair_query1256.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1212 pair1256
        1212 1256 38 2 12 13 14
        (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query1212 pair_query1256
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 35 36
        4 1 24 26 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1429 ordered_query2381
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0986 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 22 36
        34 1 25 26 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1442 ordered_query1510
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 22 35 21
        34 1 36 35 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2434 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1475 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 35 22 21
        4 1 36 34 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query2447 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1474 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_1212_1931 :
    rowColumnCheck integerGrams directData pair1212 1931 = true := by
  apply row_decoded_column integerGrams directData pair1212 pair1931
    1931 pair_query1931.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair1931
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1212 pair1931
      21 36 41 45 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1212.permutations pair_query1931.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1212 pair1931
        1212 1931 38 2 12 5 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1212 pair_query1931
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 41 45 36
        67 3 3 12 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1448 ordered_query3051
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 45 41 36
        101 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1452 ordered_query2783
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 41 45 21
        101 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2453 ordered_query3036
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 45 41 21
        67 3 6 10 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2457 ordered_query2768
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1212_2146 :
    rowColumnCheck integerGrams directData pair1212 2146 = true := by
  apply row_decoded_column integerGrams directData pair1212 pair2146
    2146 pair_query2146.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair2146
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1212 pair2146
      21 36 51 55 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1212.permutations pair_query2146.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1212 pair2146
        1212 2146 38 2 12 6 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1212 pair_query2146
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 51 55 36
        83 3 3 12 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1458 ordered_query3721
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 55 51 36
        117 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1462 ordered_query3453
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 51 55 21
        117 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2463 ordered_query3706
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 55 51 21
        83 3 6 10 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2467 ordered_query3438
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1212_2261 :
    rowColumnCheck integerGrams directData pair1212 2261 = true := by
  apply row_decoded_column integerGrams directData pair1212 pair2261
    2261 pair_query2261.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1212 pair2261
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1212 pair2261
      21 36 61 65 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1212.permutations pair_query2261.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1212 pair2261
        1212 2261 38 2 12 7 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1212 pair_query2261
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 61 65 36
        82 3 3 12 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1468 ordered_query4391
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 65 61 36
        116 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1472 ordered_query4123
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 61 65 21
        116 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2473 ordered_query4376
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 65 61 21
        82 3 6 10 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2477 ordered_query4108
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1213_0544 :
    rowColumnCheck integerGrams directData pair1213 544 = true := by
  apply row_decoded_column integerGrams directData pair1213 pair0544
    544 pair_query0544.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1213 pair0544
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1213 pair0544
      21 37 8 44 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1213.permutations pair_query0544.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1213 pair0544
        1213 544 71 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1213 pair_query0544
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 44 37
        2 1 15 17 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1415 ordered_query2985
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 44 8 37
        69 2 5 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1451 ordered_query0573
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 8 44 21
        69 2 10 14 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2487 ordered_query2969
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 44 8 21
        2 1 7 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2523 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0285 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1213_0978 :
    rowColumnCheck integerGrams directData pair1213 978 = true := by
  apply row_decoded_column integerGrams directData pair1213 pair0978
    978 pair_query0978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1213 pair0978
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1213 pair0978
      21 37 16 42 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query1213.permutations pair_query0978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1213 pair0978
        1213 978 71 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query1213 pair_query0978
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 42 37
        68 1 14 17 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1423 ordered_query2851
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0577 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 42 16 37
        3 2 6 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1449 ordered_query1109
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 16 42 21
        3 2 10 15 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2495 ordered_query2835
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 42 16 21
        68 1 7 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2521 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0284 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_1213_1173 :
    rowColumnCheck integerGrams directData pair1213 1173 = true := by
  apply row_decoded_column integerGrams directData pair1213 pair1173
    1173 pair_query1173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1213 pair1173
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1213 pair1173
      21 37 20 43 0
      0 0 0 0
      pair_query1213.permutations pair_query1173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1213 pair1173
        1213 1173 71 3 2 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1213 pair_query1173
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 43 37
        64 1 24 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1427 ordered_query2918
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0977 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 43 20 37
        7 3 3 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1450 ordered_query1377
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 20 43 21
        7 3 7 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2499 ordered_query2902
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 43 20 21
        64 1 7 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2522 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1213_1213 :
    rowColumnCheck integerGrams directData pair1213 1213 = true := by
  apply row_decoded_column integerGrams directData pair1213 pair1213
    1213 pair_query1213.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1213 pair1213
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1213 pair1213
      21 37 21 37 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query1213.permutations pair_query1213.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1213 pair1213
        1213 1213 71 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query1213 pair_query1213
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 37 37
        0 0 21 37 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1428 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 37 21 37
        71 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1444 ordered_query1444
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 21 37 21
        71 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query2500 ordered_query2500
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 21 21
        0 0 37 21 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2500 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_1213_1262 :
    rowColumnCheck integerGrams directData pair1213 1262 = true := by
  apply row_decoded_column integerGrams directData pair1213 pair1262
    1262 pair_query1262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1213 pair1262
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1213 pair1262
      21 37 22 41 0
      0 0 0 0
      pair_query1213.permutations pair_query1262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1213 pair1262
        1213 1262 71 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query1213 pair_query1262
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 41 37
        4 1 24 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1429 ordered_query2784
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0977 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 41 22 37
        67 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1448 ordered_query1511
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 22 41 21
        67 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2501 ordered_query2768
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 41 22 21
        4 1 7 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2520 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1213_1516 :
    rowColumnCheck integerGrams directData pair1213 1516 = true := by
  apply row_decoded_column integerGrams directData pair1213 pair1516
    1516 pair_query1516.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1213 pair1516
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1213 pair1516
      21 37 28 46 0
      0 0 0 0
      pair_query1213.permutations pair_query1516.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1213 pair1516
        1213 1516 71 3 2 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1213 pair_query1516
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 46 37
        32 1 35 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1435 ordered_query3119
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 46 28 37
        103 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1453 ordered_query1913
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 28 46 21
        103 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2507 ordered_query3103
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 46 28 21
        32 1 7 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2525 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0305 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1213_1760 :
    rowColumnCheck integerGrams directData pair1213 1760 = true := by
  apply row_decoded_column integerGrams directData pair1213 pair1760
    1760 pair_query1760.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1213 pair1760
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1213 pair1760
      21 37 35 45 0
      0 0 0 0
      pair_query1213.permutations pair_query1760.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1213 pair1760
        1213 1760 71 3 2 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1213 pair_query1760
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 45 37
        34 1 25 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1442 ordered_query3052
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 45 35 37
        101 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1452 ordered_query2382
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 35 45 21
        101 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2514 ordered_query3036
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 45 35 21
        34 1 7 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2524 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0315 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1213_2170 :
    rowColumnCheck integerGrams directData pair1213 2170 = true := by
  apply row_decoded_column integerGrams directData pair1213 pair2170
    2170 pair_query2170.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1213 pair2170
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1213 pair2170
      21 37 52 64 0
      0 0 0 0
      pair_query1213.permutations pair_query2170.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1213 pair2170
        1213 2170 71 3 2 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1213 pair_query2170
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 52 64 37
        19 2 6 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1459 ordered_query4325
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 64 52 37
        84 2 5 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1471 ordered_query3521
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 52 64 21
        84 2 24 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2531 ordered_query4309
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0686 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 64 52 21
        19 2 20 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2543 ordered_query3505
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1213_2195 :
    rowColumnCheck integerGrams directData pair1213 2195 = true := by
  apply row_decoded_column integerGrams directData pair1213 pair2195
    2195 pair_query2195.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1213 pair2195
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1213 pair2195
      21 37 54 62 0
      0 0 0 0
      pair_query1213.permutations pair_query2195.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1213 pair2195
        1213 2195 71 3 2 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1213 pair_query2195
        holo_map071 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 54 62 37
        85 2 5 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1461 ordered_query4191
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 62 54 37
        18 2 6 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1469 ordered_query3655
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 54 62 21
        18 2 24 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2533 ordered_query4175
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0687 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 62 54 21
        85 2 20 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2541 ordered_query3639
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0574 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1214_0602 :
    rowColumnCheck integerGrams directData pair1214 602 = true := by
  apply row_decoded_column integerGrams directData pair1214 pair0602
    602 pair_query0602.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1214 pair0602
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1214 pair0602
      21 38 9 44 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1214.permutations pair_query0602.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1214 pair0602
        1214 602 79 4 2 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1214 pair_query0602
        holo_map079 holo_dim4 holo_nums4
        entry_holo4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 9 44 38
        10 2 12 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1416 ordered_query2986
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 44 9 38
        69 2 5 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1451 ordered_query0641
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 9 44 21
        69 2 11 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2555 ordered_query2969
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 44 9 21
        10 2 5 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2590 ordered_query0624
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0143 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1214_1028 :
    rowColumnCheck integerGrams directData pair1214 1028 = true := by
  apply row_decoded_column integerGrams directData pair1214 pair1028
    1028 pair_query1028.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1214 pair1028
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1214 pair1028
      21 38 17 42 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1214.permutations pair_query1028.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1214 pair1028
        1214 1028 79 4 2 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1214 pair_query1028
        holo_map079 holo_dim4 holo_nums4
        entry_holo4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 17 42 38
        76 2 11 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1424 ordered_query2852
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 42 17 38
        3 2 6 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1449 ordered_query1177
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 17 42 21
        3 2 11 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2563 ordered_query2835
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0323 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 42 17 21
        76 2 5 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2588 ordered_query1160
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0142 (by decide +kernel))
  · exact scalar036_00

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1214_1214 :
    rowColumnCheck integerGrams directData pair1214 1214 = true := by
  apply row_decoded_column integerGrams directData pair1214 pair1214
    1214 pair_query1214.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1214 pair1214
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1214 pair1214
      21 38 21 38 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1214.permutations pair_query1214.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1214 pair1214
        1214 1214 79 4 2 2 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1214 pair_query1214
        holo_map079 holo_dim4 holo_nums4
        entry_holo4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 38 38
        0 0 21 38 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query2584
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 38 21 38
        79 4 2 2 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1445 ordered_query1445
        mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 21 38 21
        79 4 3 3 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query2567 ordered_query2567
        mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 38 21 21
        0 0 38 21 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query2584 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2567 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1215_0659 :
    rowColumnCheck integerGrams directData pair1215 659 = true := by
  apply row_decoded_column integerGrams directData pair1215 pair0659
    659 pair_query0659.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1215 pair0659
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1215 pair0659
      21 39 10 44 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1215.permutations pair_query0659.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1215 pair0659
        1215 659 207 4 2 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1215 pair_query0659
        holo_map207 holo_dim4 holo_nums4
        entry_holo4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 10 44 39
        138 2 12 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1417 ordered_query2987
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 44 10 39
        69 2 5 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1451 ordered_query0709
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 10 44 21
        69 2 12 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2623 ordered_query2969
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 44 10 21
        138 2 5 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2657 ordered_query0691
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0143 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1215_1077 :
    rowColumnCheck integerGrams directData pair1215 1077 = true := by
  apply row_decoded_column integerGrams directData pair1215 pair1077
    1077 pair_query1077.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1215 pair1077
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1215 pair1077
      21 39 18 42 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1215.permutations pair_query1077.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1215 pair1077
        1215 1077 207 4 2 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1215 pair_query1077
        holo_map207 holo_dim4 holo_nums4
        entry_holo4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 18 42 39
        204 2 11 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1425 ordered_query2853
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 42 18 39
        3 2 6 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1449 ordered_query1245
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 18 42 21
        3 2 12 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2631 ordered_query2835
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 42 18 21
        204 2 5 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2655 ordered_query1227
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0142 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1215_1215 :
    rowColumnCheck integerGrams directData pair1215 1215 = true := by
  apply row_decoded_column integerGrams directData pair1215 pair1215
    1215 pair_query1215.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1215 pair1215
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1215 pair1215
      21 39 21 39 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1215.permutations pair_query1215.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1215 pair1215
        1215 1215 207 4 2 2 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1215 pair_query1215
        holo_map207 holo_dim4 holo_nums4
        entry_holo4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 39 39
        0 0 21 39 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1446 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 39 21 39
        207 4 2 2 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1446 ordered_query1446
        mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 21 39 21
        207 4 3 3 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query2634 ordered_query2634
        mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 21 21
        0 0 39 21 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query2652 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2634 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1216_0715 :
    rowColumnCheck integerGrams directData pair1216 715 = true := by
  apply row_decoded_column integerGrams directData pair1216 pair0715
    715 pair_query0715.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1216 pair0715
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1216 pair0715
      21 40 11 44 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1216.permutations pair_query0715.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1216 pair0715
        1216 715 199 4 2 0 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1216 pair_query0715
        holo_map199 holo_dim4 holo_nums4
        entry_holo4_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 11 44 40
        130 2 12 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1418 ordered_query2988
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 44 11 40
        69 2 5 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1451 ordered_query0777
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 11 44 21
        69 2 13 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2691 ordered_query2969
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 44 11 21
        130 2 5 3 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2724 ordered_query0758
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0143 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1216_1125 :
    rowColumnCheck integerGrams directData pair1216 1125 = true := by
  apply row_decoded_column integerGrams directData pair1216 pair1125
    1125 pair_query1125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1216 pair1125
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1216 pair1125
      21 40 19 42 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query1216.permutations pair_query1125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1216 pair1125
        1216 1125 199 4 2 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query1216 pair_query1125
        holo_map199 holo_dim4 holo_nums4
        entry_holo4_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 19 42 40
        196 2 11 14 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1426 ordered_query2854
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0322 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 42 19 40
        3 2 6 4 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query1449 ordered_query1313
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 19 42 21
        3 2 13 15 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2699 ordered_query2835
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 42 19 21
        196 2 5 2 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2722 ordered_query1294
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0142 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_1216_1216 :
    rowColumnCheck integerGrams directData pair1216 1216 = true := by
  apply row_decoded_column integerGrams directData pair1216 pair1216
    1216 pair_query1216.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1216 pair1216
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1216 pair1216
      21 40 21 40 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query1216.permutations pair_query1216.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1216 pair1216
        1216 1216 199 4 2 2 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query1216 pair_query1216
        holo_map199 holo_dim4 holo_nums4
        entry_holo4_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 40 40
        0 0 21 40 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query2720
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 40 21 40
        199 4 2 2 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query1447 ordered_query1447
        mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 21 40 21
        199 4 3 3 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query2701 ordered_query2701
        mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 40 21 21
        0 0 40 21 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query2720 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2701 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_1217_0770 :
    rowColumnCheck integerGrams directData pair1217 770 = true := by
  apply row_decoded_column integerGrams directData pair1217 pair0770
    770 pair_query0770.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair0770
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1217 pair0770
      21 41 12 44 0
      0 0 0 0
      pair_query1217.permutations pair_query0770.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1217 pair0770
        1217 770 67 3 3 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1217 pair_query0770
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 12 44 41
        6 2 18 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1419 ordered_query2989
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 44 12 41
        69 2 5 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1451 ordered_query0845
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 12 44 21
        69 2 18 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2759 ordered_query2969
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 44 12 21
        6 2 5 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2791 ordered_query0825
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0149 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1217_0979 :
    rowColumnCheck integerGrams directData pair1217 979 = true := by
  apply row_decoded_column integerGrams directData pair1217 pair0979
    979 pair_query0979.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair0979
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1217 pair0979
      21 41 16 43 0
      0 0 0 0
      pair_query1217.permutations pair_query0979.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1217 pair0979
        1217 979 67 3 3 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1217 pair_query0979
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 43 41
        68 1 14 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1423 ordered_query2922
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0597 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 43 16 41
        7 3 3 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1450 ordered_query1113
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 16 43 21
        7 3 8 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2763 ordered_query2902
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 43 16 21
        68 1 27 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2790 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1084 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1217_1172 :
    rowColumnCheck integerGrams directData pair1217 1172 = true := by
  apply row_decoded_column integerGrams directData pair1217 pair1172
    1172 pair_query1172.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair1172
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1217 pair1172
      21 41 20 42 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1217.permutations pair_query1172.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1217 pair1172
        1217 1172 67 3 3 4 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1217 pair_query1172
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 42 41
        64 1 24 27 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1427 ordered_query2855
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0987 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 42 20 41
        3 2 6 5 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1449 ordered_query1381
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 20 42 21
        3 2 14 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2767 ordered_query2835
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 42 20 21
        64 1 37 34 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2789 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1514 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1217_1217 :
    rowColumnCheck integerGrams directData pair1217 1217 = true := by
  apply row_decoded_column integerGrams directData pair1217 pair1217
    1217 pair_query1217.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair1217
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1217 pair1217
      21 41 21 41 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1217.permutations pair_query1217.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1217 pair1217
        1217 1217 67 3 3 3 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1217 pair_query1217
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 41 41
        0 0 21 41 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query2788
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1448 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 41 21 41
        67 3 3 3 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1448 ordered_query1448
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 21 41 21
        67 3 10 10 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2768 ordered_query2768
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 41 21 21
        0 0 41 21 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2788 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2768 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1217_1258 :
    rowColumnCheck integerGrams directData pair1217 1258 = true := by
  apply row_decoded_column integerGrams directData pair1217 pair1258
    1258 pair_query1258.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair1258
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1217 pair1258
      21 41 22 37 0
      0 0 0 0
      pair_query1217.permutations pair_query1258.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1217 pair1258
        1217 1258 67 3 3 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1217 pair_query1258
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 37 41
        4 1 24 7 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1429 ordered_query2520
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0967 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 37 22 41
        71 3 2 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1444 ordered_query1515
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 22 37 21
        71 3 9 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2769 ordered_query2500
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 37 22 21
        4 1 17 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2784 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0714 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1217_1554 :
    rowColumnCheck integerGrams directData pair1217 1554 = true := by
  apply row_decoded_column integerGrams directData pair1217 pair1554
    1554 pair_query1554.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair1554
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1217 pair1554
      21 41 29 46 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1217.permutations pair_query1554.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1217 pair1554
        1217 1554 67 3 3 5 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1217 pair_query1554
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 46 41
        36 2 26 14 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1436 ordered_query3123
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0742 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 46 29 41
        103 3 5 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1453 ordered_query1984
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 29 46 21
        103 3 9 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2776 ordered_query3103
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 46 29 21
        36 2 5 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2793 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0163 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1217_1791 :
    rowColumnCheck integerGrams directData pair1217 1791 = true := by
  apply row_decoded_column integerGrams directData pair1217 pair1791
    1791 pair_query1791.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair1791
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1217 pair1791
      21 41 36 45 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1217.permutations pair_query1791.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1217 pair1791
        1217 1791 67 3 3 6 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1217 pair_query1791
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 45 41
        38 2 22 14 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1443 ordered_query3056
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0630 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 45 36 41
        101 3 6 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1452 ordered_query2453
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 36 45 21
        101 3 9 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2783 ordered_query3036
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 45 36 21
        38 2 5 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2792 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0167 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1217_2184 :
    rowColumnCheck integerGrams directData pair1217 2184 = true := by
  apply row_decoded_column integerGrams directData pair1217 pair2184
    2184 pair_query2184.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair2184
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1217 pair2184
      21 41 53 64 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query1217.permutations pair_query2184.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1217 pair2184
        1217 2184 67 3 3 7 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1217 pair_query2184
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 53 64 41
        23 3 3 17 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1460 ordered_query4329
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 64 53 41
        84 2 5 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1471 ordered_query3592
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 53 64 21
        84 2 26 14 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2800 ordered_query4309
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0742 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 64 53 21
        23 3 14 10 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2811 ordered_query3572
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_1217_2196 :
    rowColumnCheck integerGrams directData pair1217 2196 = true := by
  apply row_decoded_column integerGrams directData pair1217 pair2196
    2196 pair_query2196.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1217 pair2196
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1217 pair2196
      21 41 54 63 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1217.permutations pair_query2196.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1217 pair2196
        1217 2196 67 3 3 8 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1217 pair_query2196
        holo_map067 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 54 63 41
        85 2 5 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1461 ordered_query4262
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 63 54 41
        22 3 3 15 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1470 ordered_query3659
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 54 63 21
        22 3 16 10 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2801 ordered_query4242
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 63 54 21
        85 2 22 14 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2810 ordered_query3639
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0630 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1218_0044 :
    rowColumnCheck integerGrams directData pair1218 44 = true := by
  apply row_decoded_column integerGrams directData pair1218 pair0044
    44 pair_query0044.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair0044
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1218 pair0044
      21 42 0 44 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1218.permutations pair_query0044.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1218 pair0044
        1218 44 3 2 6 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1218 pair_query0044
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 44 42
        70 2 17 14 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1407 ordered_query2990
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0490 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 44 0 42
        69 2 5 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1451 ordered_query0042
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 0 44 21
        69 2 17 14 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2814 ordered_query2969
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0490 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 44 0 21
        70 2 5 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2858 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0140 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1218_0973 :
    rowColumnCheck integerGrams directData pair1218 973 = true := by
  apply row_decoded_column integerGrams directData pair1218 pair0973
    973 pair_query0973.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair0973
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1218 pair0973
      21 42 16 37 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1218.permutations pair_query0973.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1218 pair0973
        1218 973 3 2 6 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1218 pair_query0973
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 37 42
        68 1 14 7 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1423 ordered_query2521
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0567 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 37 16 42
        71 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1444 ordered_query1114
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 16 37 21
        71 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2830 ordered_query2500
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 37 16 21
        68 1 17 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2851 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0684 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1218_1024 :
    rowColumnCheck integerGrams directData pair1218 1024 = true := by
  apply row_decoded_column integerGrams directData pair1218 pair1024
    1024 pair_query1024.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair1024
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1218 pair1024
      21 42 17 38 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1218.permutations pair_query1024.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1218 pair1024
        1218 1024 3 2 6 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1218 pair_query1024
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 17 38 42
        76 2 11 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1424 ordered_query2588
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 38 17 42
        79 4 2 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1445 ordered_query1181
        mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 17 38 21
        79 4 4 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2831 ordered_query2567
        mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 38 17 21
        76 2 14 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2852 ordered_query1160
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0394 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1218_1074 :
    rowColumnCheck integerGrams directData pair1218 1074 = true := by
  apply row_decoded_column integerGrams directData pair1218 pair1074
    1074 pair_query1074.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair1074
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1218 pair1074
      21 42 18 39 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1218.permutations pair_query1074.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1218 pair1074
        1218 1074 3 2 6 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1218 pair_query1074
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 18 39 42
        204 2 11 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1425 ordered_query2655
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 39 18 42
        207 4 2 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1446 ordered_query1248
        mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 18 39 21
        207 4 4 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2832 ordered_query2634
        mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 39 18 21
        204 2 14 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2853 ordered_query1227
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0394 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1218_1123 :
    rowColumnCheck integerGrams directData pair1218 1123 = true := by
  apply row_decoded_column integerGrams directData pair1218 pair1123
    1123 pair_query1123.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair1123
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1218 pair1123
      21 42 19 40 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1218.permutations pair_query1123.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1218 pair1123
        1218 1123 3 2 6 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1218 pair_query1123
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 19 40 42
        196 2 11 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1426 ordered_query2722
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 40 19 42
        199 4 2 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1447 ordered_query1315
        mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 19 40 21
        199 4 4 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2833 ordered_query2701
        mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 40 19 21
        196 2 14 2 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2854 ordered_query1294
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0394 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1218_1171 :
    rowColumnCheck integerGrams directData pair1218 1171 = true := by
  apply row_decoded_column integerGrams directData pair1218 pair1171
    1171 pair_query1171.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair1171
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1218 pair1171
      21 42 20 41 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1218.permutations pair_query1171.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1218 pair1171
        1218 1171 3 2 6 5 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1218 pair_query1171
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 41 42
        64 1 24 37 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1427 ordered_query2789
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0997 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 41 20 42
        67 3 3 4 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1448 ordered_query1382
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 20 41 21
        67 3 9 10 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2834 ordered_query2768
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 41 20 21
        64 1 27 34 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2855 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1114 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1218_1218 :
    rowColumnCheck integerGrams directData pair1218 1218 = true := by
  apply row_decoded_column integerGrams directData pair1218 pair1218
    1218 pair_query1218.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair1218
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1218 pair1218
      21 42 21 42 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1218.permutations pair_query1218.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1218 pair1218
        1218 1218 3 2 6 6 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1218 pair_query1218
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 42 42
        0 0 21 42 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query2856
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1449 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 42 21 42
        3 2 6 6 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1449 ordered_query1449
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 21 42 21
        3 2 15 15 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2835 ordered_query2835
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 42 21 21
        0 0 42 21 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2856 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2835 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1218_1264 :
    rowColumnCheck integerGrams directData pair1218 1264 = true := by
  apply row_decoded_column integerGrams directData pair1218 pair1264
    1264 pair_query1264.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair1264
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1218 pair1264
      21 42 22 43 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1218.permutations pair_query1264.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1218 pair1264
        1218 1264 3 2 6 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1218 pair_query1264
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 43 42
        4 1 24 37 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1429 ordered_query2923
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0997 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 43 22 42
        7 3 3 4 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1450 ordered_query1516
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 22 43 21
        7 3 9 10 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2836 ordered_query2902
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 43 22 21
        4 1 27 34 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2857 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1114 (by decide +kernel))
  · exact scalar063_00

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1218_1311 :
    rowColumnCheck integerGrams directData pair1218 1311 = true := by
  apply row_decoded_column integerGrams directData pair1218 pair1311
    1311 pair_query1311.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair1311
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1218 pair1311
      21 42 23 46 0
      0 0 0 0
      pair_query1218.permutations pair_query1311.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1218 pair1311
        1218 1311 3 2 6 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1218 pair_query1311
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 23 46 42
        100 2 25 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1430 ordered_query3124
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0714 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 46 23 42
        103 3 5 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1453 ordered_query1583
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 23 46 21
        103 3 8 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2837 ordered_query3103
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 46 23 21
        100 2 5 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2860 ordered_query1562
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0160 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1218_1590 :
    rowColumnCheck integerGrams directData pair1218 1590 = true := by
  apply row_decoded_column integerGrams directData pair1218 pair1590
    1590 pair_query1590.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair1590
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1218 pair1590
      21 42 30 45 0
      0 0 0 0
      pair_query1218.permutations pair_query1590.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1218 pair1590
        1218 1590 3 2 6 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1218 pair_query1590
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 45 42
        102 2 21 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1437 ordered_query3057
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0602 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 45 30 42
        101 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1452 ordered_query2052
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 30 45 21
        101 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2844 ordered_query3036
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 45 30 21
        102 2 5 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2859 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1218_2085 :
    rowColumnCheck integerGrams directData pair1218 2085 = true := by
  apply row_decoded_column integerGrams directData pair1218 pair2085
    2085 pair_query2085.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair2085
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1218 pair2085
      21 42 47 64 0
      0 0 0 0
      pair_query1218.permutations pair_query2085.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1218 pair2085
        1218 2085 3 2 6 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1218 pair_query2085
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 47 64 42
        87 3 2 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1454 ordered_query4330
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 64 47 42
        84 2 5 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1471 ordered_query3191
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 47 64 21
        84 2 25 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2861 ordered_query4309
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0714 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 64 47 21
        87 3 14 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2878 ordered_query3170
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1218_2190 :
    rowColumnCheck integerGrams directData pair1218 2190 = true := by
  apply row_decoded_column integerGrams directData pair1218 pair2190
    2190 pair_query2190.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair2190
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1218 pair2190
      21 42 54 57 0
      0 0 0 0
      pair_query1218.permutations pair_query2190.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1218 pair2190
        1218 2190 3 2 6 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1218 pair_query2190
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 54 57 42
        85 2 5 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1461 ordered_query3861
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 57 54 42
        86 3 2 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1464 ordered_query3660
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 54 57 21
        86 3 16 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2868 ordered_query3840
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 57 54 21
        85 2 21 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2871 ordered_query3639
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0602 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1218_2211 :
    rowColumnCheck integerGrams directData pair1218 2211 = true := by
  apply row_decoded_column integerGrams directData pair1218 pair2211
    2211 pair_query2211.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair2211
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1218 pair2211
      21 42 55 66 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1218.permutations pair_query2211.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1218 pair2211
        1218 2211 3 2 6 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1218 pair_query2211
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 55 66 42
        117 3 6 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1462 ordered_query4464
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 66 55 42
        118 3 5 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1473 ordered_query3727
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 55 66 21
        118 3 16 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2869 ordered_query4443
        First066Data.first066_mixed_map118 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 66 55 21
        117 3 14 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2880 ordered_query3706
        First066Data.first066_mixed_map117 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0264 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1218_2221 :
    rowColumnCheck integerGrams directData pair1218 2221 = true := by
  apply row_decoded_column integerGrams directData pair1218 pair2221
    2221 pair_query2221.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1218 pair2221
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1218 pair2221
      21 42 56 65 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1218.permutations pair_query2221.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1218 pair2221
        1218 2221 3 2 6 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1218 pair_query2221
        holo_map003 holo_dim2 holo_nums2
        entry_holo2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 56 65 42
        119 3 5 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1463 ordered_query4397
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 65 56 42
        116 3 6 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1472 ordered_query3794
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 56 65 21
        116 3 16 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2870 ordered_query4376
        First066Data.first066_mixed_map116 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 65 56 21
        119 3 14 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2879 ordered_query3773
        mixed_map119 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1219_0302 :
    rowColumnCheck integerGrams directData pair1219 302 = true := by
  apply row_decoded_column integerGrams directData pair1219 pair0302
    302 pair_query0302.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1219 pair0302
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1219 pair0302
      21 43 4 44 0
      0 0 0 0
      pair_query1219.permutations pair_query0302.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1219 pair0302
        1219 302 7 3 3 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1219 pair_query0302
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 4 44 43
        66 2 18 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1411 ordered_query2991
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 44 4 43
        69 2 5 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1451 ordered_query0311
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 4 44 21
        69 2 19 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2885 ordered_query2969
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0546 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 44 4 21
        66 2 5 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2925 ordered_query0289
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0149 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1219_0977 :
    rowColumnCheck integerGrams directData pair1219 977 = true := by
  apply row_decoded_column integerGrams directData pair1219 pair0977
    977 pair_query0977.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1219 pair0977
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1219 pair0977
      21 43 16 41 0
      0 0 0 0
      pair_query1219.permutations pair_query0977.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1219 pair0977
        1219 977 7 3 3 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1219 pair_query0977
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 41 43
        68 1 14 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1423 ordered_query2790
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0587 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 41 16 43
        67 3 3 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1448 ordered_query1115
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 16 41 21
        67 3 8 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2897 ordered_query2768
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 41 16 21
        68 1 37 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2922 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1484 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1219_1167 :
    rowColumnCheck integerGrams directData pair1219 1167 = true := by
  apply row_decoded_column integerGrams directData pair1219 pair1167
    1167 pair_query1167.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1219 pair1167
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1219 pair1167
      21 43 20 37 0
      0 0 0 0
      pair_query1219.permutations pair_query1167.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1219 pair1167
        1219 1167 7 3 3 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1219 pair_query1167
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 37 43
        64 1 24 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1427 ordered_query2522
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0967 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 37 20 43
        71 3 2 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1444 ordered_query1383
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 20 37 21
        71 3 10 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2901 ordered_query2500
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 37 20 21
        64 1 17 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2918 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0714 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1219_1219 :
    rowColumnCheck integerGrams directData pair1219 1219 = true := by
  apply row_decoded_column integerGrams directData pair1219 pair1219
    1219 pair_query1219.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1219 pair1219
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1219 pair1219
      21 43 21 43 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1219.permutations pair_query1219.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1219 pair1219
        1219 1219 7 3 3 3 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1219 pair_query1219
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 43 43
        0 0 21 43 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query2924
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1450 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 43 21 43
        7 3 3 3 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1450 ordered_query1450
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 21 43 21
        7 3 10 10 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2902 ordered_query2902
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 43 21 21
        0 0 43 21 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2924 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2902 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1219_1263 :
    rowColumnCheck integerGrams directData pair1219 1263 = true := by
  apply row_decoded_column integerGrams directData pair1219 pair1263
    1263 pair_query1263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1219 pair1263
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1219 pair1263
      21 43 22 42 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1219.permutations pair_query1263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1219 pair1263
        1219 1263 7 3 3 4 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1219 pair_query1263
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 42 43
        4 1 24 27 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1429 ordered_query2857
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0987 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 42 22 43
        3 2 6 7 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1449 ordered_query1517
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 22 42 21
        3 2 16 15 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2903 ordered_query2835
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0463 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 42 22 21
        4 1 37 34 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2923 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1514 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1219_1477 :
    rowColumnCheck integerGrams directData pair1219 1477 = true := by
  apply row_decoded_column integerGrams directData pair1219 pair1477
    1477 pair_query1477.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1219 pair1477
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1219 pair1477
      21 43 27 46 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1219.permutations pair_query1477.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1219 pair1477
        1219 1477 7 3 3 5 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1219 pair_query1477
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 27 46 43
        96 2 26 14 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1434 ordered_query3125
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0742 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 46 27 43
        103 3 5 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1453 ordered_query1852
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 27 46 21
        103 3 10 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2908 ordered_query3103
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 46 27 21
        96 2 5 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2927 ordered_query1830
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0163 (by decide +kernel))
  · exact scalar056_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1219_1728 :
    rowColumnCheck integerGrams directData pair1219 1728 = true := by
  apply row_decoded_column integerGrams directData pair1219 pair1728
    1728 pair_query1728.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1219 pair1728
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1219 pair1728
      21 43 34 45 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1219.permutations pair_query1728.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1219 pair1728
        1219 1728 7 3 3 6 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1219 pair_query1728
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 34 45 43
        98 2 22 14 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1441 ordered_query3058
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0630 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 45 34 43
        101 3 6 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1452 ordered_query2321
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 34 45 21
        101 3 10 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2915 ordered_query3036
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 45 34 21
        98 2 5 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2926 ordered_query2299
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0167 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1219_2155 :
    rowColumnCheck integerGrams directData pair1219 2155 = true := by
  apply row_decoded_column integerGrams directData pair1219 pair2155
    2155 pair_query2155.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1219 pair2155
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1219 pair2155
      21 43 51 64 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query1219.permutations pair_query2155.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1219 pair2155
        1219 2155 7 3 3 7 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1219 pair_query2155
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 51 64 43
        83 3 3 17 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1458 ordered_query4331
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 64 51 43
        84 2 5 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1471 ordered_query3460
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 51 64 21
        84 2 27 14 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2932 ordered_query4309
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0770 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 64 51 21
        83 3 14 10 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2945 ordered_query3438
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_1219_2194 :
    rowColumnCheck integerGrams directData pair1219 2194 = true := by
  apply row_decoded_column integerGrams directData pair1219 pair2194
    2194 pair_query2194.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1219 pair2194
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1219 pair2194
      21 43 54 61 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1219.permutations pair_query2194.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1219 pair2194
        1219 2194 7 3 3 8 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1219 pair_query2194
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 54 61 43
        85 2 5 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1461 ordered_query4130
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 61 54 43
        82 3 3 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1468 ordered_query3661
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 54 61 21
        82 3 16 10 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2935 ordered_query4108
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 61 54 21
        85 2 23 14 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2942 ordered_query3639
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0658 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_1220_0042 :
    rowColumnCheck integerGrams directData pair1220 42 = true := by
  apply row_decoded_column integerGrams directData pair1220 pair0042
    42 pair_query0042.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair0042
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1220 pair0042
      21 44 0 42 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query1220.permutations pair_query0042.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1220 pair0042
        1220 42 69 2 5 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query1220 pair_query0042
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 0 42 44
        70 2 17 5 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1407 ordered_query2858
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0481 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 42 0 44
        3 2 6 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1449 ordered_query0044
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 0 42 21
        3 2 17 15 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2948 ordered_query2835
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0491 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 42 0 21
        70 2 14 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2990 ordered_query0021
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0392 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_1220_0301 :
    rowColumnCheck integerGrams directData pair1220 301 = true := by
  apply row_decoded_column integerGrams directData pair1220 pair0301
    301 pair_query0301.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair0301
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1220 pair0301
      21 44 4 43 0
      0 0 0 0
      pair_query1220.permutations pair_query0301.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1220 pair0301
        1220 301 69 2 5 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1220 pair_query0301
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 4 43 44
        66 2 18 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1411 ordered_query2925
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 43 4 44
        7 3 3 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1450 ordered_query0312
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 4 43 21
        7 3 11 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2952 ordered_query2902
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 43 4 21
        66 2 14 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2991 ordered_query0289
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0401 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1220_0537 :
    rowColumnCheck integerGrams directData pair1220 537 = true := by
  apply row_decoded_column integerGrams directData pair1220 pair0537
    537 pair_query0537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair0537
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1220 pair0537
      21 44 8 37 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query1220.permutations pair_query0537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1220 pair0537
        1220 537 69 2 5 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query1220 pair_query0537
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 37 44
        2 1 15 7 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query2523
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0607 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 37 8 44
        71 3 2 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1444 ordered_query0580
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 8 37 21
        71 3 11 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2956 ordered_query2500
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 37 8 21
        2 1 17 5 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2985 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0685 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_1220_0596 :
    rowColumnCheck integerGrams directData pair1220 596 = true := by
  apply row_decoded_column integerGrams directData pair1220 pair0596
    596 pair_query0596.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair0596
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1220 pair0596
      21 44 9 38 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1220.permutations pair_query0596.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1220 pair0596
        1220 596 69 2 5 2 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1220 pair_query0596
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 9 38 44
        10 2 12 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1416 ordered_query2590
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 38 9 44
        79 4 2 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1445 ordered_query0647
        mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 9 38 21
        79 4 5 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2957 ordered_query2567
        mixed_map079 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 38 9 21
        10 2 14 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2986 ordered_query0624
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0395 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1220_0654 :
    rowColumnCheck integerGrams directData pair1220 654 = true := by
  apply row_decoded_column integerGrams directData pair1220 pair0654
    654 pair_query0654.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair0654
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1220 pair0654
      21 44 10 39 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1220.permutations pair_query0654.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1220 pair0654
        1220 654 69 2 5 3 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1220 pair_query0654
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 10 39 44
        138 2 12 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1417 ordered_query2657
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 39 10 44
        207 4 2 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1446 ordered_query0714
        mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 10 39 21
        207 4 5 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2958 ordered_query2634
        mixed_map207 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 39 10 21
        138 2 14 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2987 ordered_query0691
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0395 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1220_0711 :
    rowColumnCheck integerGrams directData pair1220 711 = true := by
  apply row_decoded_column integerGrams directData pair1220 pair0711
    711 pair_query0711.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair0711
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1220 pair0711
      21 44 11 40 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query1220.permutations pair_query0711.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1220 pair0711
        1220 711 69 2 5 4 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query1220 pair_query0711
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 11 40 44
        130 2 12 5 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1418 ordered_query2724
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 40 11 44
        199 4 2 0 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1447 ordered_query0781
        mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 11 40 21
        199 4 5 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2959 ordered_query2701
        mixed_map199 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 40 11 21
        130 2 14 3 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2988 ordered_query0758
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0395 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_1220_0767 :
    rowColumnCheck integerGrams directData pair1220 767 = true := by
  apply row_decoded_column integerGrams directData pair1220 pair0767
    767 pair_query0767.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair0767
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1220 pair0767
      21 44 12 41 0
      0 0 0 0
      pair_query1220.permutations pair_query0767.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1220 pair0767
        1220 767 69 2 5 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query1220 pair_query0767
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 12 41 44
        6 2 18 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1419 ordered_query2791
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 41 12 44
        67 3 3 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1448 ordered_query0848
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 12 41 21
        67 3 11 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2960 ordered_query2768
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 41 12 21
        6 2 14 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2989 ordered_query0825
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0401 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1220_1220 :
    rowColumnCheck integerGrams directData pair1220 1220 = true := by
  apply row_decoded_column integerGrams directData pair1220 pair1220
    1220 pair_query1220.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair1220
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1220 pair1220
      21 44 21 44 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query1220.permutations pair_query1220.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1220 pair1220
        1220 1220 69 2 5 5 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query1220 pair_query1220
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 44 44
        0 0 21 44 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query2992
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1451 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 44 21 44
        69 2 5 5 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1451 ordered_query1451
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 21 44 21
        69 2 14 14 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2969 ordered_query2969
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 44 21 21
        0 0 44 21 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2992 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2969 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_1220_1515 :
    rowColumnCheck integerGrams directData pair1220 1515 = true := by
  apply row_decoded_column integerGrams directData pair1220 pair1515
    1515 pair_query1515.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair1515
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1220 pair1515
      21 44 28 45 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1220.permutations pair_query1515.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1220 pair1515
        1220 1515 69 2 5 6 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1220 pair_query1515
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 45 44
        32 1 35 27 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1435 ordered_query3059
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 45 28 44
        101 3 6 5 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1452 ordered_query1920
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 28 45 21
        101 3 13 12 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2976 ordered_query3036
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 45 28 21
        32 1 37 25 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2993 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1505 (by decide +kernel))
  · exact scalar063_00

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_1220_1761 :
    rowColumnCheck integerGrams directData pair1220 1761 = true := by
  apply row_decoded_column integerGrams directData pair1220 pair1761
    1761 pair_query1761.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair1761
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1220 pair1761
      21 44 35 46 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query1220.permutations pair_query1761.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1220 pair1761
        1220 1761 69 2 5 7 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query1220 pair_query1761
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 46 44
        34 1 25 37 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1442 ordered_query3126
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 46 35 44
        103 3 5 6 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1453 ordered_query2389
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 35 46 21
        103 3 12 13 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2983 ordered_query3103
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 46 35 21
        34 1 27 35 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2994 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1115 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_1220_2083 :
    rowColumnCheck integerGrams directData pair1220 2083 = true := by
  apply row_decoded_column integerGrams directData pair1220 pair2083
    2083 pair_query2083.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair2083
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1220 pair2083
      21 44 47 62 0
      0 0 0 0
      pair_query1220.permutations pair_query2083.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1220 pair2083
        1220 2083 69 2 5 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1220 pair_query2083
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 47 62 44
        87 3 2 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1454 ordered_query4198
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 62 47 44
        18 2 6 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1469 ordered_query3193
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 47 62 21
        18 2 25 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2995 ordered_query4175
        First066Data.first066_mixed_map018 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0715 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 62 47 21
        87 3 15 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3010 ordered_query3170
        mixed_map087 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0277 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1220_2154 :
    rowColumnCheck integerGrams directData pair1220 2154 = true := by
  apply row_decoded_column integerGrams directData pair1220 pair2154
    2154 pair_query2154.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair2154
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1220 pair2154
      21 44 51 63 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query1220.permutations pair_query2154.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1220 pair2154
        1220 2154 69 2 5 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query1220 pair_query2154
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 51 63 44
        83 3 3 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1458 ordered_query4265
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 63 51 44
        22 3 3 14 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1470 ordered_query3461
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 51 63 21
        22 3 17 10 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2999 ordered_query4242
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 63 51 21
        83 3 15 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3011 ordered_query3438
        mixed_map083 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_1220_2163 :
    rowColumnCheck integerGrams directData pair1220 2163 = true := by
  apply row_decoded_column integerGrams directData pair1220 pair2163
    2163 pair_query2163.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair2163
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1220 pair2163
      21 44 52 57 0
      0 0 0 0
      pair_query1220.permutations pair_query2163.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1220 pair2163
        1220 2163 69 2 5 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query1220 pair_query2163
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 52 57 44
        19 2 6 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1459 ordered_query3863
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 57 52 44
        86 3 2 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1464 ordered_query3528
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 52 57 21
        86 3 17 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3000 ordered_query3840
        First066Data.first066_mixed_map086 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 57 52 21
        19 2 21 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3005 ordered_query3505
        First066Data.first066_mixed_map019 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0603 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1220_2181 :
    rowColumnCheck integerGrams directData pair1220 2181 = true := by
  apply row_decoded_column integerGrams directData pair1220 pair2181
    2181 pair_query2181.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1220 pair2181
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1220 pair2181
      21 44 53 61 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query1220.permutations pair_query2181.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1220 pair2181
        1220 2181 69 2 5 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query1220 pair_query2181
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 53 61 44
        23 3 3 16 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1460 ordered_query4131
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 61 53 44
        82 3 3 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1468 ordered_query3595
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 53 61 21
        82 3 17 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3001 ordered_query4108
        First066Data.first066_mixed_map082 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 61 53 21
        23 3 15 10 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3009 ordered_query3572
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_1221_0546 :
    rowColumnCheck integerGrams directData pair1221 546 = true := by
  apply row_decoded_column integerGrams directData pair1221 pair0546
    546 pair_query0546.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1221 pair0546
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1221 pair0546
      21 45 8 46 0
      0 0 0 0
      pair_query1221.permutations pair_query0546.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1221 pair0546
        1221 546 101 3 6 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1221 pair_query0546
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 8 46 45
        2 1 15 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1415 ordered_query3127
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 46 8 45
        103 3 5 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1453 ordered_query0581
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 8 46 21
        103 3 11 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3023 ordered_query3103
        mixed_map103 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 46 8 21
        2 1 27 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3061 ordered_query0557
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1085 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1221_1221 :
    rowColumnCheck integerGrams directData pair1221 1221 = true := by
  apply row_decoded_column integerGrams directData pair1221 pair1221
    1221 pair_query1221.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1221 pair1221
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1221 pair1221
      21 45 21 45 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query1221.permutations pair_query1221.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1221 pair1221
        1221 1221 101 3 6 6 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query1221 pair_query1221
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 45 45
        0 0 21 45 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1452 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 45 21 45
        101 3 6 6 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1452 ordered_query1452
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 21 45 21
        101 3 12 12 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3036 ordered_query3036
        First066Data.first066_mixed_map101 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 21 21
        0 0 45 21 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3036 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_1221_1514 :
    rowColumnCheck integerGrams directData pair1221 1514 = true := by
  apply row_decoded_column integerGrams directData pair1221 pair1514
    1514 pair_query1514.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1221 pair1514
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1221 pair1514
      21 45 28 44 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query1221.permutations pair_query1514.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1221 pair1514
        1221 1514 101 3 6 5 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query1221 pair_query1514
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 44 45
        32 1 35 37 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1435 ordered_query2993
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1437 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 44 28 45
        69 2 5 6 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1451 ordered_query1921
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 28 44 21
        69 2 15 14 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3043 ordered_query2969
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 44 28 21
        32 1 27 25 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3059 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1105 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_1221_1587 :
    rowColumnCheck integerGrams directData pair1221 1587 = true := by
  apply row_decoded_column integerGrams directData pair1221 pair1587
    1587 pair_query1587.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1221 pair1587
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1221 pair1587
      21 45 30 42 0
      0 0 0 0
      pair_query1221.permutations pair_query1587.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1221 pair1587
        1221 1587 101 3 6 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1221 pair_query1587
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 30 42 45
        102 2 21 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1437 ordered_query2859
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0593 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 42 30 45
        3 2 6 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1449 ordered_query2055
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 30 42 21
        3 2 18 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3045 ordered_query2835
        First066Data.first066_mixed_map003 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0519 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 42 30 21
        102 2 14 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3057 ordered_query2031
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0416 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1221_1726 :
    rowColumnCheck integerGrams directData pair1221 1726 = true := by
  apply row_decoded_column integerGrams directData pair1221 pair1726
    1726 pair_query1726.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1221 pair1726
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1221 pair1726
      21 45 34 43 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query1221.permutations pair_query1726.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1221 pair1726
        1221 1726 101 3 6 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query1221 pair_query1726
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 34 43 45
        98 2 22 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1441 ordered_query2926
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0621 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 43 34 45
        7 3 3 6 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1450 ordered_query2323
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 34 43 21
        7 3 12 10 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3049 ordered_query2902
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 43 34 21
        98 2 14 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3058 ordered_query2299
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0419 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_1221_1752 :
    rowColumnCheck integerGrams directData pair1221 1752 = true := by
  apply row_decoded_column integerGrams directData pair1221 pair1752
    1752 pair_query1752.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1221 pair1752
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1221 pair1752
      21 45 35 37 0
      0 0 0 0
      pair_query1221.permutations pair_query1752.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1221 pair1752
        1221 1752 101 3 6 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query1221 pair_query1752
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 37 45
        34 1 25 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1442 ordered_query2524
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 37 35 45
        71 3 2 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1444 ordered_query2390
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 35 37 21
        71 3 12 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3050 ordered_query2500
        mixed_map071 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 37 35 21
        34 1 17 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3052 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0715 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_1221_1787 :
    rowColumnCheck integerGrams directData pair1221 1787 = true := by
  apply row_decoded_column integerGrams directData pair1221 pair1787
    1787 pair_query1787.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair1221 pair1787
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair1221 pair1787
      21 45 36 41 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query1221.permutations pair_query1787.permutations
      (row_hnum_of_cached_queries integerGrams directData pair1221 pair1787
        1221 1787 101 3 6 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query1221 pair_query1787
        holo_map101 holo_dim3 holo_nums3
        entry_holo3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 41 45
        38 2 22 5 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1443 ordered_query2792
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0621 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 41 36 45
        67 3 3 6 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1448 ordered_query2457
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 36 41 21
        67 3 12 10 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3051 ordered_query2768
        mixed_map067 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 41 36 21
        38 2 14 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3056 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0419 (by decide +kernel))
  · exact scalar056_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
