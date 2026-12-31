/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First002/Proofs/ColumnBatches/Batch001.coefficient_0152_0631
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Entries002Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First002.Ordered002Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Entries003Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First003.Ordered003Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.MapsAndSupport020
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.MapsAndSupport021
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Pairs021Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.MapsAndSupport022
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.MapsAndSupport029
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Pairs050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.MapsAndSupport051
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Pairs051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Pairs051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.MapsAndSupport052
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Pairs052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Pairs052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Entries053Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Pairs055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Pairs056Part04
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part05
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0152_0631 :
    rowColumnCheck integerGrams directData pair0152 631 = true := by
  apply row_decoded_column integerGrams directData pair0152 pair0631
    631 pair_query0631.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0152 pair0631
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0152 pair0631
      2 21 10 16 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0152.permutations pair_query0631.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0152 pair0631
        152 631 206 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0152 pair_query0631
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 16 21
        68 1 2 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 16 10 21
        138 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0150 ordered_query0691
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 10 16 2
        138 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1417 ordered_query1074
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 10 2
        68 1 14 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1423 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0572 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0152_0688 :
    rowColumnCheck integerGrams directData pair0152 688 = true := by
  apply row_decoded_column integerGrams directData pair0152 pair0688
    688 pair_query0688.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0152 pair0688
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0152 pair0688
      2 21 11 17 0
      0 0 0 0
      pair_query0152.permutations pair_query0688.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0152 pair0688
        152 688 206 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0152 pair_query0688
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 11 17 21
        76 2 8 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0145 ordered_query1160
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 17 11 21
        130 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0151 ordered_query0758
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 11 17 2
        130 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1418 ordered_query1141
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 17 11 2
        76 2 11 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1424 ordered_query0739
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0152_0853 :
    rowColumnCheck integerGrams directData pair0152 853 = true := by
  apply row_decoded_column integerGrams directData pair0152 pair0853
    853 pair_query0853.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0152 pair0853
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0152 pair0853
      2 21 14 20 0
      0 0 0 0
      pair_query0152.permutations pair_query0853.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0152 pair0853
        152 853 206 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0152 pair_query0853
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 20 21
        64 1 2 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 20 14 21
        142 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0154 ordered_query0959
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 14 20 2
        142 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1421 ordered_query1342
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 14 2
        64 1 24 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1427 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0972 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0152_1385 :
    rowColumnCheck integerGrams directData pair0152 1385 = true := by
  apply row_decoded_column integerGrams directData pair0152 pair1385
    1385 pair_query1385.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0152 pair1385
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0152 pair1385
      2 21 25 35 0
      0 0 0 0
      pair_query0152.permutations pair_query1385.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0152 pair1385
        152 1385 206 3 0 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0152 pair_query1385
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 35 21
        34 1 2 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query2366
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 35 25 21
        236 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0169 ordered_query1696
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 25 35 2
        236 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1432 ordered_query2347
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 35 25 2
        34 1 25 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1442 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1012 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0152_1502 :
    rowColumnCheck integerGrams directData pair0152 1502 = true := by
  apply row_decoded_column integerGrams directData pair0152 pair1502
    1502 pair_query1502.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0152 pair1502
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0152 pair1502
      2 21 28 32 0
      0 0 0 0
      pair_query0152.permutations pair_query1502.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0152 pair1502
        152 1502 206 3 0 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0152 pair_query1502
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 28 32 21
        238 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0162 ordered_query2165
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 28 21
        32 1 2 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query1897
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 28 32 2
        32 1 35 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1435 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 32 28 2
        238 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1439 ordered_query1878
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0153_0153 :
    rowColumnCheck integerGrams directData pair0153 153 = true := by
  apply row_decoded_column integerGrams directData pair0153 pair0153
    153 pair_query0153.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0153 pair0153
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0153 pair0153
      2 22 2 22 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0153.permutations pair_query0153.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0153 pair0153
        153 153 202 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0153 pair_query0153
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 22 22
        0 0 2 22 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query1496
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 22 2 22
        202 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0156 ordered_query0156
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 2 22 2
        202 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1476 ordered_query1476
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 22 2 2
        0 0 22 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1496 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1476 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0153_0402 :
    rowColumnCheck integerGrams directData pair0153 402 = true := by
  apply row_decoded_column integerGrams directData pair0153 pair0402
    402 pair_query0402.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0153 pair0402
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0153 pair0402
      2 22 6 21 0
      0 0 0 0
      pair_query0153.permutations pair_query0402.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0153 pair0402
        153 402 202 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0153 pair_query0402
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 21 22
        4 1 2 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query1429
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 21 6 22
        206 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0155 ordered_query0424
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 6 21 2
        206 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1480 ordered_query1409
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 21 6 2
        4 1 34 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1495 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1372 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0153_0635 :
    rowColumnCheck integerGrams directData pair0153 635 = true := by
  apply row_decoded_column integerGrams directData pair0153 pair0635
    635 pair_query0635.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0153 pair0635
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0153 pair0635
      2 22 10 20 0
      0 0 0 0
      pair_query0153.permutations pair_query0635.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0153 pair0635
        153 635 202 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0153 pair_query0635
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 20 22
        68 1 2 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query1362
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 20 10 22
        142 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0154 ordered_query0692
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 10 20 2
        142 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1484 ordered_query1342
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 20 10 2
        68 1 34 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1494 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1372 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0153_0744 :
    rowColumnCheck integerGrams directData pair0153 744 = true := by
  apply row_decoded_column integerGrams directData pair0153 pair0744
    744 pair_query0744.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0153 pair0744
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0153 pair0744
      2 22 12 18 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0153.permutations pair_query0744.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0153 pair0744
        153 744 202 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0153 pair_query0744
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 12 18 22
        200 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0146 ordered_query1228
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 12 22
        2 1 2 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query0826
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 12 18 2
        2 1 16 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1486 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0652 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 18 12 2
        200 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1492 ordered_query0806
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0153_0799 :
    rowColumnCheck integerGrams directData pair0153 799 = true := by
  apply row_decoded_column integerGrams directData pair0153 pair0799
    799 pair_query0799.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0153 pair0799
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0153 pair0799
      2 22 13 19 0
      0 0 0 0
      pair_query0153.permutations pair_query0799.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0153 pair0799
        153 799 202 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0153 pair_query0799
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 13 19 22
        192 2 8 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0147 ordered_query1295
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 19 13 22
        10 2 8 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0153 ordered_query0893
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 13 19 2
        10 2 13 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1487 ordered_query1275
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 19 13 2
        192 2 11 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1493 ordered_query0873
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0153_0849 :
    rowColumnCheck integerGrams directData pair0153 849 = true := by
  apply row_decoded_column integerGrams directData pair0153 pair0849
    849 pair_query0849.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0153 pair0849
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0153 pair0849
      2 22 14 16 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0153.permutations pair_query0849.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0153 pair0849
        153 849 202 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0153 pair_query0849
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 16 22
        64 1 2 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query1094
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 16 14 22
        138 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0150 ordered_query0960
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 14 16 2
        138 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1488 ordered_query1074
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 16 14 2
        64 1 14 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1490 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0572 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0153_0902 :
    rowColumnCheck integerGrams directData pair0153 902 = true := by
  apply row_decoded_column integerGrams directData pair0153 pair0902
    902 pair_query0902.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0153 pair0902
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0153 pair0902
      2 22 15 17 0
      0 0 0 0
      pair_query0153.permutations pair_query0902.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0153 pair0902
        153 902 202 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0153 pair_query0902
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 15 17 22
        72 2 8 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0149 ordered_query1161
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 17 15 22
        130 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0151 ordered_query1027
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 15 17 2
        130 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1489 ordered_query1141
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 17 15 2
        72 2 11 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1491 ordered_query1007
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0153_1386 :
    rowColumnCheck integerGrams directData pair0153 1386 = true := by
  apply row_decoded_column integerGrams directData pair0153 pair1386
    1386 pair_query1386.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0153 pair1386
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0153 pair1386
      2 22 25 36 0
      0 0 0 0
      pair_query0153.permutations pair_query1386.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0153 pair1386
        153 1386 202 3 0 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0153 pair_query1386
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 36 22
        34 1 2 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query2434
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 36 25 22
        232 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0170 ordered_query1697
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 25 36 2
        232 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1499 ordered_query2414
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 36 25 2
        34 1 26 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1510 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1052 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0153_1540 :
    rowColumnCheck integerGrams directData pair0153 1540 = true := by
  apply row_decoded_column integerGrams directData pair0153 pair1540
    1540 pair_query1540.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0153 pair1540
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0153 pair1540
      2 22 29 32 0
      0 0 0 0
      pair_query0153.permutations pair_query1540.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0153 pair1540
        153 1540 202 3 0 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0153 pair_query1540
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 29 32 22
        234 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0163 ordered_query2166
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 29 22
        32 1 2 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query1965
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 29 32 2
        32 1 36 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1503 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1452 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 32 29 2
        234 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1506 ordered_query1945
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0154_0025 :
    rowColumnCheck integerGrams directData pair0154 25 = true := by
  apply row_decoded_column integerGrams directData pair0154 pair0025
    25 pair_query0025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair0025
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0154 pair0025
      2 23 0 25 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query0154.permutations pair_query0025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0154 pair0025
        154 25 170 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query0154 pair_query0025
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 25 23
        136 1 10 15 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query0134 ordered_query1698
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 0 23
        34 1 2 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query0159 ordered_query0023
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 0 25 2
        34 1 10 12 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query1541 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 25 0 2
        136 1 5 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query1566 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0200 (by decide +kernel))
  · exact scalar030_05

theorem coefficient_0154_0092 :
    rowColumnCheck integerGrams directData pair0154 92 = true := by
  apply row_decoded_column integerGrams directData pair0154 pair0092
    92 pair_query0092.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair0092
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0154 pair0092
      2 23 1 26 0
      0 0 0 0
      pair_query0154.permutations pair_query0092.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0154 pair0092
        154 92 170 2 1 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0154 pair_query0092
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 26 23
        128 1 20 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0135 ordered_query1765
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0815 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 26 1 23
        42 2 8 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0160 ordered_query0090
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 1 26 2
        42 2 10 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1542 ordered_query1744
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 26 1 2
        128 1 5 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1567 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0230 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0154_0154 :
    rowColumnCheck integerGrams directData pair0154 154 = true := by
  apply row_decoded_column integerGrams directData pair0154 pair0154
    154 pair_query0154.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair0154
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0154 pair0154
      2 23 2 23 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query0154.permutations pair_query0154.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0154 pair0154
        154 154 170 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query0154 pair_query0154
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 23 23
        0 0 2 23 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0136 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 23 2 23
        170 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0157 ordered_query0157
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 2 23 2
        170 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query1543 ordered_query1543
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 2 2
        0 0 23 2 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query1564 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1543 (by decide +kernel))
  · exact scalar030_07

theorem coefficient_0154_0219 :
    rowColumnCheck integerGrams directData pair0154 219 = true := by
  apply row_decoded_column integerGrams directData pair0154 pair0219
    219 pair_query0219.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair0219
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0154 pair0219
      2 23 3 24 0
      0 0 0 0
      pair_query0154.permutations pair_query0219.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0154 pair0219
        154 219 170 2 1 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0154 pair_query0219
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 24 23
        8 1 20 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0137 ordered_query1631
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0815 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 24 3 23
        162 2 8 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0158 ordered_query0224
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 3 24 2
        162 2 10 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1544 ordered_query1610
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 24 3 2
        8 1 5 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1565 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0230 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0154_0408 :
    rowColumnCheck integerGrams directData pair0154 408 = true := by
  apply row_decoded_column integerGrams directData pair0154 pair0408
    408 pair_query0408.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair0408
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0154 pair0408
      2 23 6 27 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0154.permutations pair_query0408.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0154 pair0408
        154 408 170 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0154 pair_query0408
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 27 23
        4 1 2 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query1832
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 27 6 23
        174 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0161 ordered_query0425
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 6 27 2
        174 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1547 ordered_query1811
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 27 6 2
        4 1 5 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1568 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0212 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0154_0643 :
    rowColumnCheck integerGrams directData pair0154 643 = true := by
  apply row_decoded_column integerGrams directData pair0154 pair0643
    643 pair_query0643.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair0643
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0154 pair0643
      2 23 10 28 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0154.permutations pair_query0643.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0154 pair0643
        154 643 170 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0154 pair_query0643
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 28 23
        68 1 2 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query1899
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 28 10 23
        238 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0162 ordered_query0693
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 10 28 2
        238 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1551 ordered_query1878
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 28 10 2
        68 1 5 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1569 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0212 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0154_0862 :
    rowColumnCheck integerGrams directData pair0154 862 = true := by
  apply row_decoded_column integerGrams directData pair0154 pair0862
    862 pair_query0862.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair0862
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0154 pair0862
      2 23 14 29 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0154.permutations pair_query0862.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0154 pair0862
        154 862 170 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0154 pair_query0862
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 29 23
        64 1 2 15 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query1966
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 29 14 23
        234 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0163 ordered_query0961
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 14 29 2
        234 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1555 ordered_query1945
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 29 14 2
        64 1 5 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1570 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0212 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0154_0968 :
    rowColumnCheck integerGrams directData pair0154 968 = true := by
  apply row_decoded_column integerGrams directData pair0154 pair0968
    968 pair_query0968.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair0968
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0154 pair0968
      2 23 16 32 0
      0 0 0 0
      pair_query0154.permutations pair_query0968.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0154 pair0968
        154 968 170 2 1 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0154 pair_query0968
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 16 32 23
        138 2 1 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0150 ordered_query2167
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 16 23
        32 1 2 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query1095
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 16 32 2
        32 1 20 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1557 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0812 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 32 16 2
        138 2 20 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1573 ordered_query1074
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0154_1019 :
    rowColumnCheck integerGrams directData pair0154 1019 = true := by
  apply row_decoded_column integerGrams directData pair0154 pair1019
    1019 pair_query1019.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair1019
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0154 pair1019
      2 23 17 33 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0154.permutations pair_query1019.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0154 pair1019
        154 1019 170 2 1 12 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0154 pair_query1019
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 17 33 23
        130 2 8 25 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0151 ordered_query2234
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 33 17 23
        40 2 8 25 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0167 ordered_query1162
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 17 33 2
        40 2 20 19 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1558 ordered_query2213
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 33 17 2
        130 2 20 19 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1574 ordered_query1141
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0154_1065 :
    rowColumnCheck integerGrams directData pair0154 1065 = true := by
  apply row_decoded_column integerGrams directData pair0154 pair1065
    1065 pair_query1065.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair1065
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0154 pair1065
      2 23 18 30 0
      0 0 0 0
      pair_query0154.permutations pair_query1065.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0154 pair1065
        154 1065 170 2 1 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0154 pair_query1065
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 30 23
        2 1 2 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 30 18 23
        168 2 1 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0164 ordered_query1229
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 18 30 2
        168 2 20 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1559 ordered_query2012
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 18 2
        2 1 20 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1571 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0812 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0154_1114 :
    rowColumnCheck integerGrams directData pair0154 1114 = true := by
  apply row_decoded_column integerGrams directData pair0154 pair1114
    1114 pair_query1114.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair1114
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0154 pair1114
      2 23 19 31 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0154.permutations pair_query1114.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0154 pair1114
        154 1114 170 2 1 13 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0154 pair_query1114
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 19 31 23
        10 2 8 25 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0153 ordered_query2100
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 31 19 23
        160 2 8 25 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0165 ordered_query1296
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 19 31 2
        160 2 20 19 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1560 ordered_query2079
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 31 19 2
        10 2 20 19 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1572 ordered_query1275
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0154_1878 :
    rowColumnCheck integerGrams directData pair0154 1878 = true := by
  apply row_decoded_column integerGrams directData pair0154 pair1878
    1878 pair_query1878.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair1878
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0154 pair1878
      2 23 39 45 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0154.permutations pair_query1878.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0154 pair1878
        154 1878 170 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0154 pair_query1878
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 45 23
        1 1 2 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 45 39 23
        171 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0179 ordered_query2636
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 39 45 2
        171 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1580 ordered_query3017
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 39 2
        1 1 8 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0332 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0154_2113 :
    rowColumnCheck integerGrams directData pair0154 2113 = true := by
  apply row_decoded_column integerGrams directData pair0154 pair2113
    2113 pair_query2113.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair2113
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0154 pair2113
      2 23 49 55 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0154.permutations pair_query2113.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0154 pair2113
        154 2113 170 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0154 pair_query2113
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 55 23
        17 1 2 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 55 49 23
        187 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0189 ordered_query3306
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 49 55 2
        187 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1590 ordered_query3687
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 49 2
        17 1 8 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0332 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0154_2248 :
    rowColumnCheck integerGrams directData pair0154 2248 = true := by
  apply row_decoded_column integerGrams directData pair0154 pair2248
    2248 pair_query2248.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0154 pair2248
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0154 pair2248
      2 23 59 65 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0154.permutations pair_query2248.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0154 pair2248
        154 2248 170 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0154 pair_query2248
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 65 23
        16 1 2 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 65 59 23
        186 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0199 ordered_query3976
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 59 65 2
        186 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1600 ordered_query4357
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 59 2
        16 1 8 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0332 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0155_0026 :
    rowColumnCheck integerGrams directData pair0155 26 = true := by
  apply row_decoded_column integerGrams directData pair0155 pair0026
    26 pair_query0026.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair0026
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0155 pair0026
      2 24 0 26 0
      0 0 0 0
      pair_query0155.permutations pair_query0026.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0155 pair0026
        155 26 162 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0155 pair_query0026
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 26 24
        136 1 10 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0134 ordered_query1766
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 26 0 24
        42 2 8 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0160 ordered_query0024
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 0 26 2
        42 2 17 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1608 ordered_query1744
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 26 0 2
        136 1 25 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1634 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1000 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0155_0091 :
    rowColumnCheck integerGrams directData pair0155 91 = true := by
  apply row_decoded_column integerGrams directData pair0155 pair0091
    91 pair_query0091.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair0091
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0155 pair0091
      2 24 1 25 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0155.permutations pair_query0091.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0155 pair0091
        155 91 162 2 8 9 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0155 pair_query0091
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 25 24
        128 1 20 25 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0135 ordered_query1699
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0825 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 1 24
        34 1 2 1 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query0091
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 1 25 2
        34 1 11 12 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1609 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0452 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 25 1 2
        128 1 35 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1633 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1430 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0155_0155 :
    rowColumnCheck integerGrams directData pair0155 155 = true := by
  apply row_decoded_column integerGrams directData pair0155 pair0155
    155 pair_query0155.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair0155
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0155 pair0155
      2 24 2 24 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0155.permutations pair_query0155.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0155 pair0155
        155 155 162 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0155 pair_query0155
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 24 24
        0 0 2 24 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query1632
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 24 2 24
        162 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0158 ordered_query0158
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 2 24 2
        162 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1610 ordered_query1610
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 24 2 2
        0 0 24 2 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1632 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1610 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0155_0218 :
    rowColumnCheck integerGrams directData pair0155 218 = true := by
  apply row_decoded_column integerGrams directData pair0155 pair0218
    218 pair_query0218.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair0218
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0155 pair0218
      2 24 3 23 0
      0 0 0 0
      pair_query0155.permutations pair_query0218.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0155 pair0218
        155 218 162 2 8 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0155 pair_query0218
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 23 24
        8 1 20 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0137 ordered_query1565
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0805 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 23 3 24
        170 2 1 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0157 ordered_query0225
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 3 23 2
        170 2 18 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1611 ordered_query1543
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 23 3 2
        8 1 15 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1631 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0630 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0155_0468 :
    rowColumnCheck integerGrams directData pair0155 468 = true := by
  apply row_decoded_column integerGrams directData pair0155 pair0468
    468 pair_query0468.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair0468
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0155 pair0468
      2 24 7 27 0
      0 0 0 0
      pair_query0155.permutations pair_query0468.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0155 pair0468
        155 468 162 2 8 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0155 pair_query0468
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 7 27 24
        12 2 8 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0141 ordered_query1833
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 27 7 24
        174 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0161 ordered_query0493
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 7 27 2
        174 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1615 ordered_query1811
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 27 7 2
        12 2 3 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1635 ordered_query0471
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0103 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0155_0699 :
    rowColumnCheck integerGrams directData pair0155 699 = true := by
  apply row_decoded_column integerGrams directData pair0155 pair0699
    699 pair_query0699.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair0699
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0155 pair0699
      2 24 11 28 0
      0 0 0 0
      pair_query0155.permutations pair_query0699.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0155 pair0699
        155 699 162 2 8 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0155 pair_query0699
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 11 28 24
        76 2 8 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0145 ordered_query1900
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 28 11 24
        238 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0162 ordered_query0761
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 11 28 2
        238 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1619 ordered_query1878
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 28 11 2
        76 2 3 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1636 ordered_query0739
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0103 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0155_0914 :
    rowColumnCheck integerGrams directData pair0155 914 = true := by
  apply row_decoded_column integerGrams directData pair0155 pair0914
    914 pair_query0914.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair0914
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0155 pair0914
      2 24 15 29 0
      0 0 0 0
      pair_query0155.permutations pair_query0914.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0155 pair0914
        155 914 162 2 8 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0155 pair_query0914
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 15 29 24
        72 2 8 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0149 ordered_query1967
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 29 15 24
        234 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0163 ordered_query1029
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 15 29 2
        234 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1623 ordered_query1945
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 29 15 2
        72 2 3 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1637 ordered_query1007
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0103 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0155_0969 :
    rowColumnCheck integerGrams directData pair0155 969 = true := by
  apply row_decoded_column integerGrams directData pair0155 pair0969
    969 pair_query0969.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair0969
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0155 pair0969
      2 24 16 33 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0155.permutations pair_query0969.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0155 pair0969
        155 969 162 2 8 10 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0155 pair_query0969
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 16 33 24
        138 2 1 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0150 ordered_query2235
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 33 16 24
        40 2 8 24 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0167 ordered_query1096
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 16 33 2
        40 2 21 19 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1624 ordered_query2213
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 33 16 2
        138 2 22 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1641 ordered_query1074
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
  · exact scalar047_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0155_1018 :
    rowColumnCheck integerGrams directData pair0155 1018 = true := by
  apply row_decoded_column integerGrams directData pair0155 pair1018
    1018 pair_query1018.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair1018
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0155 pair1018
      2 24 17 32 0
      0 0 0 0
      pair_query0155.permutations pair_query1018.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0155 pair1018
        155 1018 162 2 8 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0155 pair_query1018
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 17 32 24
        130 2 8 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0151 ordered_query2168
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 17 24
        32 1 2 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query1163
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 17 32 2
        32 1 21 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1625 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0852 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 32 17 2
        130 2 23 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1640 ordered_query1141
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0155_1066 :
    rowColumnCheck integerGrams directData pair0155 1066 = true := by
  apply row_decoded_column integerGrams directData pair0155 pair1066
    1066 pair_query1066.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair1066
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0155 pair1066
      2 24 18 31 0
      0 0 0 0
      pair_query0155.permutations pair_query1066.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0155 pair1066
        155 1066 162 2 8 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0155 pair_query1066
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 31 24
        2 1 2 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query2101
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 31 18 24
        160 2 8 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0165 ordered_query1230
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 18 31 2
        160 2 23 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1626 ordered_query2079
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 31 18 2
        2 1 21 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1639 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0852 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0155_1113 :
    rowColumnCheck integerGrams directData pair0155 1113 = true := by
  apply row_decoded_column integerGrams directData pair0155 pair1113
    1113 pair_query1113.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair1113
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0155 pair1113
      2 24 19 30 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0155.permutations pair_query1113.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0155 pair1113
        155 1113 162 2 8 11 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0155 pair_query1113
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 19 30 24
        10 2 8 24 28
        1 1 (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0153 ordered_query2034
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 30 19 24
        168 2 1 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0164 ordered_query1297
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 19 30 2
        168 2 22 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1627 ordered_query2012
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 30 19 2
        10 2 21 19 28
        1 1 (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1638 ordered_query1275
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_0155_1905 :
    rowColumnCheck integerGrams directData pair0155 1905 = true := by
  apply row_decoded_column integerGrams directData pair0155 pair1905
    1905 pair_query1905.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair1905
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0155 pair1905
      2 24 40 45 0
      0 0 0 0
      pair_query0155.permutations pair_query1905.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0155 pair1905
        155 1905 162 2 8 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0155 pair_query1905
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 40 45 24
        9 2 8 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0174 ordered_query3039
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 45 40 24
        171 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0179 ordered_query2704
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 40 45 2
        171 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1648 ordered_query3017
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 45 40 2
        9 2 6 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1653 ordered_query2682
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0155_2130 :
    rowColumnCheck integerGrams directData pair0155 2130 = true := by
  apply row_decoded_column integerGrams directData pair0155 pair2130
    2130 pair_query2130.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair2130
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0155 pair2130
      2 24 50 55 0
      0 0 0 0
      pair_query0155.permutations pair_query2130.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0155 pair2130
        155 2130 162 2 8 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0155 pair_query2130
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 50 55 24
        25 2 8 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0184 ordered_query3709
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 55 50 24
        187 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0189 ordered_query3374
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 50 55 2
        187 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1658 ordered_query3687
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 55 50 2
        25 2 6 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1663 ordered_query3352
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0155_2255 :
    rowColumnCheck integerGrams directData pair0155 2255 = true := by
  apply row_decoded_column integerGrams directData pair0155 pair2255
    2255 pair_query2255.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0155 pair2255
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0155 pair2255
      2 24 60 65 0
      0 0 0 0
      pair_query0155.permutations pair_query2255.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0155 pair2255
        155 2255 162 2 8 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0155 pair_query2255
        holo_map162 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 60 65 24
        24 2 8 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0194 ordered_query4379
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 65 60 24
        186 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0199 ordered_query4044
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 60 65 2
        186 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1668 ordered_query4357
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 65 60 2
        24 2 6 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1673 ordered_query4022
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0156_0023 :
    rowColumnCheck integerGrams directData pair0156 23 = true := by
  apply row_decoded_column integerGrams directData pair0156 pair0023
    23 pair_query0023.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair0023
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0156 pair0023
      2 25 0 23 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0156.permutations pair_query0023.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0156 pair0023
        156 23 34 1 2 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0156 pair_query0023
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 23 25
        136 1 10 5 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0134 ordered_query1566
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0405 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 23 0 25
        170 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0157 ordered_query0025
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 0 23 2
        170 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query1675 ordered_query1543
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 23 0 2
        136 1 15 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query1698 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0600 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0156_0090 :
    rowColumnCheck integerGrams directData pair0156 90 = true := by
  apply row_decoded_column integerGrams directData pair0156 pair0090
    90 pair_query0090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair0090
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0156 pair0090
      2 25 1 24 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0156.permutations pair_query0090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0156 pair0090
        156 90 34 1 2 1 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0156 pair_query0090
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 24 25
        128 1 20 35 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0135 ordered_query1633
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0835 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 24 1 25
        162 2 8 9 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0158 ordered_query0092
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 1 24 2
        162 2 18 19 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query1676 ordered_query1610
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 24 1 2
        128 1 25 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1699 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1030 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0156_0156 :
    rowColumnCheck integerGrams directData pair0156 156 = true := by
  apply row_decoded_column integerGrams directData pair0156 pair0156
    156 pair_query0156.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair0156
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0156 pair0156
      2 25 2 25 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0156.permutations pair_query0156.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0156 pair0156
        156 156 34 1 2 2 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0156 pair_query0156
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 25 25
        0 0 2 25 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query1700
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 2 25
        34 1 2 2 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query0159
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 2 25 2
        34 1 12 12 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query1677 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 25 2 2
        0 0 25 2 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query1700 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1677 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0156_0221 :
    rowColumnCheck integerGrams directData pair0156 221 = true := by
  apply row_decoded_column integerGrams directData pair0156 pair0221
    221 pair_query0221.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair0221
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0156 pair0221
      2 25 3 26 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0156.permutations pair_query0221.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0156 pair0221
        156 221 34 1 2 3 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0156 pair_query0221
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 26 25
        8 1 20 35 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0137 ordered_query1767
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0835 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 26 3 25
        42 2 8 9 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0160 ordered_query0226
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 3 26 2
        42 2 18 19 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query1678 ordered_query1744
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 26 3 2
        8 1 25 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1701 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1030 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0156_0285 :
    rowColumnCheck integerGrams directData pair0156 285 = true := by
  apply row_decoded_column integerGrams directData pair0156 pair0285
    285 pair_query0285.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair0285
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0156 pair0285
      2 25 4 27 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0156.permutations pair_query0285.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0156 pair0285
        156 285 34 1 2 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0156 pair_query0285
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 4 27 25
        140 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0138 ordered_query1834
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 27 4 25
        174 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0161 ordered_query0293
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 4 27 2
        174 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1679 ordered_query1811
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 27 4 2
        140 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1702 ordered_query0270
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0156_0528 :
    rowColumnCheck integerGrams directData pair0156 528 = true := by
  apply row_decoded_column integerGrams directData pair0156 pair0528
    528 pair_query0528.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair0528
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0156 pair0528
      2 25 8 28 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0156.permutations pair_query0528.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0156 pair0528
        156 528 34 1 2 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0156 pair_query0528
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 8 28 25
        204 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0142 ordered_query1901
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 28 8 25
        238 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0162 ordered_query0561
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 8 28 2
        238 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1683 ordered_query1878
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 28 8 2
        204 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1703 ordered_query0538
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0156_0755 :
    rowColumnCheck integerGrams directData pair0156 755 = true := by
  apply row_decoded_column integerGrams directData pair0156 pair0755
    755 pair_query0755.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair0755
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0156 pair0755
      2 25 12 29 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0156.permutations pair_query0755.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0156 pair0755
        156 755 34 1 2 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0156 pair_query0755
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 12 29 25
        200 2 1 12 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0146 ordered_query1968
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 29 12 25
        234 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0163 ordered_query0829
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 12 29 2
        234 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1687 ordered_query1945
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 29 12 2
        200 2 3 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1704 ordered_query0806
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0094 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0156_0966 :
    rowColumnCheck integerGrams directData pair0156 966 = true := by
  apply row_decoded_column integerGrams directData pair0156 pair0966
    966 pair_query0966.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair0966
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0156 pair0966
      2 25 16 30 0
      0 0 0 0
      pair_query0156.permutations pair_query0966.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0156 pair0966
        156 966 34 1 2 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0156 pair_query0966
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 16 30 25
        138 2 1 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0150 ordered_query2035
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 30 16 25
        168 2 1 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0164 ordered_query1097
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 16 30 2
        168 2 21 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1691 ordered_query2012
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 30 16 2
        138 2 21 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1705 ordered_query1074
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0156_1017 :
    rowColumnCheck integerGrams directData pair0156 1017 = true := by
  apply row_decoded_column integerGrams directData pair0156 pair1017
    1017 pair_query1017.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair1017
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0156 pair1017
      2 25 17 31 0
      0 0 0 0
      pair_query0156.permutations pair_query1017.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0156 pair1017
        156 1017 34 1 2 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0156 pair_query1017
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 17 31 25
        130 2 8 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0151 ordered_query2102
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 31 17 25
        160 2 8 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0165 ordered_query1164
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 17 31 2
        160 2 22 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1692 ordered_query2079
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 31 17 2
        130 2 22 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1706 ordered_query1141
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0156_1067 :
    rowColumnCheck integerGrams directData pair0156 1067 = true := by
  apply row_decoded_column integerGrams directData pair0156 pair1067
    1067 pair_query1067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair1067
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0156 pair1067
      2 25 18 32 0
      0 0 0 0
      pair_query0156.permutations pair_query1067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0156 pair1067
        156 1067 34 1 2 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0156 pair_query1067
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 32 25
        2 1 2 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query2169
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 18 25
        32 1 2 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query1231
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 18 32 2
        32 1 22 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1693 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0892 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 32 18 2
        2 1 22 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1707 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0892 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0156_1116 :
    rowColumnCheck integerGrams directData pair0156 1116 = true := by
  apply row_decoded_column integerGrams directData pair0156 pair1116
    1116 pair_query1116.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair1116
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0156 pair1116
      2 25 19 33 0
      0 0 0 0
      pair_query0156.permutations pair_query1116.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0156 pair1116
        156 1116 34 1 2 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0156 pair_query1116
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 19 33 25
        10 2 8 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0153 ordered_query2236
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 33 19 25
        40 2 8 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0167 ordered_query1298
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 19 33 2
        40 2 22 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1694 ordered_query2213
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 33 19 2
        10 2 22 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1708 ordered_query1275
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0156_1164 :
    rowColumnCheck integerGrams directData pair0156 1164 = true := by
  apply row_decoded_column integerGrams directData pair0156 pair1164
    1164 pair_query1164.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair1164
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0156 pair1164
      2 25 20 34 0
      0 0 0 0
      pair_query0156.permutations pair_query1164.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0156 pair1164
        156 1164 34 1 2 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0156 pair_query1164
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 20 34 25
        142 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0154 ordered_query2303
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 34 20 25
        172 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0168 ordered_query1365
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 20 34 2
        172 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1695 ordered_query2280
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 34 20 2
        142 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1709 ordered_query1342
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0156_1211 :
    rowColumnCheck integerGrams directData pair0156 1211 = true := by
  apply row_decoded_column integerGrams directData pair0156 pair1211
    1211 pair_query1211.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair1211
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0156 pair1211
      2 25 21 35 0
      0 0 0 0
      pair_query0156.permutations pair_query1211.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0156 pair1211
        156 1211 34 1 2 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0156 pair_query1211
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 21 35 25
        206 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0155 ordered_query2370
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 35 21 25
        236 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0169 ordered_query1432
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 21 35 2
        236 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1696 ordered_query2347
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 35 21 2
        206 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1710 ordered_query1409
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0156_1257 :
    rowColumnCheck integerGrams directData pair0156 1257 = true := by
  apply row_decoded_column integerGrams directData pair0156 pair1257
    1257 pair_query1257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair1257
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0156 pair1257
      2 25 22 36 0
      0 0 0 0
      pair_query0156.permutations pair_query1257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0156 pair1257
        156 1257 34 1 2 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0156 pair_query1257
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 22 36 25
        202 3 0 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0156 ordered_query2437
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 36 22 25
        232 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0170 ordered_query1499
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 22 36 2
        232 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1697 ordered_query2414
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 36 22 2
        202 3 14 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1711 ordered_query1476
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0156_1821 :
    rowColumnCheck integerGrams directData pair0156 1821 = true := by
  apply row_decoded_column integerGrams directData pair0156 pair1821
    1821 pair_query1821.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair1821
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0156 pair1821
      2 25 37 45 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0156.permutations pair_query1821.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0156 pair1821
        156 1821 34 1 2 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0156 pair_query1821
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 45 25
        137 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0171 ordered_query3040
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 45 37 25
        171 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0179 ordered_query2504
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 37 45 2
        171 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1712 ordered_query3017
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 45 37 2
        137 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1720 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0156_2004 :
    rowColumnCheck integerGrams directData pair0156 2004 = true := by
  apply row_decoded_column integerGrams directData pair0156 pair2004
    2004 pair_query2004.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair2004
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0156 pair2004
      2 25 44 46 0
      0 0 0 0
      pair_query0156.permutations pair_query2004.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0156 pair2004
        156 2004 34 1 2 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0156 pair_query2004
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 44 46 25
        139 3 0 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0178 ordered_query3107
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 46 44 25
        169 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0180 ordered_query2973
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 44 46 2
        169 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1719 ordered_query3084
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 46 44 2
        139 3 5 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1721 ordered_query2950
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0156_2076 :
    rowColumnCheck integerGrams directData pair0156 2076 = true := by
  apply row_decoded_column integerGrams directData pair0156 pair2076
    2076 pair_query2076.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair2076
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0156 pair2076
      2 25 47 55 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0156.permutations pair_query2076.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0156 pair2076
        156 2076 34 1 2 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0156 pair_query2076
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 55 25
        153 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0181 ordered_query3710
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 55 47 25
        187 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0189 ordered_query3174
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 47 55 2
        187 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1722 ordered_query3687
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 55 47 2
        153 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1730 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0156_2189 :
    rowColumnCheck integerGrams directData pair0156 2189 = true := by
  apply row_decoded_column integerGrams directData pair0156 pair2189
    2189 pair_query2189.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair2189
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0156 pair2189
      2 25 54 56 0
      0 0 0 0
      pair_query0156.permutations pair_query2189.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0156 pair2189
        156 2189 34 1 2 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0156 pair_query2189
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 54 56 25
        155 3 0 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0188 ordered_query3777
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 56 54 25
        185 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0190 ordered_query3643
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 54 56 2
        185 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1729 ordered_query3754
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 56 54 2
        155 3 5 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1731 ordered_query3620
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0156_2231 :
    rowColumnCheck integerGrams directData pair0156 2231 = true := by
  apply row_decoded_column integerGrams directData pair0156 pair2231
    2231 pair_query2231.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair2231
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0156 pair2231
      2 25 57 65 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0156.permutations pair_query2231.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0156 pair2231
        156 2231 34 1 2 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0156 pair_query2231
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 65 25
        152 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0191 ordered_query4380
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 65 57 25
        186 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0199 ordered_query3844
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 57 65 2
        186 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1732 ordered_query4357
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 65 57 2
        152 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1740 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0156_2274 :
    rowColumnCheck integerGrams directData pair0156 2274 = true := by
  apply row_decoded_column integerGrams directData pair0156 pair2274
    2274 pair_query2274.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0156 pair2274
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0156 pair2274
      2 25 64 66 0
      0 0 0 0
      pair_query0156.permutations pair_query2274.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0156 pair2274
        156 2274 34 1 2 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0156 pair_query2274
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 64 66 25
        154 3 0 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0198 ordered_query4447
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 66 64 25
        184 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0200 ordered_query4313
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 64 66 2
        184 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1739 ordered_query4424
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 66 64 2
        154 3 5 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1741 ordered_query4290
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0157_0024 :
    rowColumnCheck integerGrams directData pair0157 24 = true := by
  apply row_decoded_column integerGrams directData pair0157 pair0024
    24 pair_query0024.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair0024
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0157 pair0024
      2 26 0 24 0
      0 0 0 0
      pair_query0157.permutations pair_query0024.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0157 pair0024
        157 24 42 2 8 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0157 pair_query0024
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 24 26
        136 1 10 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0134 ordered_query1634
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0425 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 24 0 26
        162 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0158 ordered_query0026
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 0 24 2
        162 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1742 ordered_query1610
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 24 0 2
        136 1 35 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1766 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1400 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0157_0089 :
    rowColumnCheck integerGrams directData pair0157 89 = true := by
  apply row_decoded_column integerGrams directData pair0157 pair0089
    89 pair_query0089.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair0089
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0157 pair0089
      2 26 1 23 0
      0 0 0 0
      pair_query0157.permutations pair_query0089.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0157 pair0089
        157 89 42 2 8 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0157 pair_query0089
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 23 26
        128 1 20 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0135 ordered_query1567
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0805 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 23 1 26
        170 2 1 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0157 ordered_query0093
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 1 23 2
        170 2 19 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1743 ordered_query1543
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 23 1 2
        128 1 15 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1765 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0630 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0157_0157 :
    rowColumnCheck integerGrams directData pair0157 157 = true := by
  apply row_decoded_column integerGrams directData pair0157 pair0157
    157 pair_query0157.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair0157
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0157 pair0157
      2 26 2 26 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0157.permutations pair_query0157.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0157 pair0157
        157 157 42 2 8 8 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0157 pair_query0157
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 26 26
        0 0 2 26 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query1768
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 26 2 26
        42 2 8 8 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0160 ordered_query0160
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 2 26 2
        42 2 19 19 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1744 ordered_query1744
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 26 2 2
        0 0 26 2 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1768 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1744 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0157_0220 :
    rowColumnCheck integerGrams directData pair0157 220 = true := by
  apply row_decoded_column integerGrams directData pair0157 pair0220
    220 pair_query0220.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair0220
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0157 pair0220
      2 26 3 25 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0157.permutations pair_query0220.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0157 pair0220
        157 220 42 2 8 9 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0157 pair_query0220
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 25 26
        8 1 20 25 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0137 ordered_query1701
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0825 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 3 26
        34 1 2 3 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query0227
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 3 25 2
        34 1 13 12 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1745 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0532 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 25 3 2
        8 1 35 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1767 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1430 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0157_0347 :
    rowColumnCheck integerGrams directData pair0157 347 = true := by
  apply row_decoded_column integerGrams directData pair0157 pair0347
    347 pair_query0347.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair0347
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0157 pair0347
      2 26 5 27 0
      0 0 0 0
      pair_query0157.permutations pair_query0347.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0157 pair0347
        157 347 42 2 8 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0157 pair_query0347
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 5 27 26
        132 2 8 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0139 ordered_query1835
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 27 5 26
        174 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0161 ordered_query0361
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 5 27 2
        174 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1747 ordered_query1811
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 27 5 2
        132 2 3 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1769 ordered_query0337
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0103 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0157_0586 :
    rowColumnCheck integerGrams directData pair0157 586 = true := by
  apply row_decoded_column integerGrams directData pair0157 pair0586
    586 pair_query0586.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair0586
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0157 pair0586
      2 26 9 28 0
      0 0 0 0
      pair_query0157.permutations pair_query0586.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0157 pair0586
        157 586 42 2 8 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0157 pair_query0586
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 9 28 26
        196 2 8 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0143 ordered_query1902
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 28 9 26
        238 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0162 ordered_query0629
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 9 28 2
        238 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1751 ordered_query1878
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 28 9 2
        196 2 3 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1770 ordered_query0605
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0103 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0157_0809 :
    rowColumnCheck integerGrams directData pair0157 809 = true := by
  apply row_decoded_column integerGrams directData pair0157 pair0809
    809 pair_query0809.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair0809
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0157 pair0809
      2 26 13 29 0
      0 0 0 0
      pair_query0157.permutations pair_query0809.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0157 pair0809
        157 809 42 2 8 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0157 pair_query0809
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 13 29 26
        192 2 8 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0147 ordered_query1969
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 29 13 26
        234 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0163 ordered_query0897
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 13 29 2
        234 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1755 ordered_query1945
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 29 13 2
        192 2 3 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1771 ordered_query0873
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0103 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0157_0967 :
    rowColumnCheck integerGrams directData pair0157 967 = true := by
  apply row_decoded_column integerGrams directData pair0157 pair0967
    967 pair_query0967.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair0967
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0157 pair0967
      2 26 16 31 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0157.permutations pair_query0967.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0157 pair0967
        157 967 42 2 8 10 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0157 pair_query0967
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 16 31 26
        138 2 1 26 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0150 ordered_query2103
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 31 16 26
        160 2 8 24 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0165 ordered_query1098
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 16 31 2
        160 2 21 19 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1758 ordered_query2079
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 31 16 2
        138 2 23 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1773 ordered_query1074
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0157_1016 :
    rowColumnCheck integerGrams directData pair0157 1016 = true := by
  apply row_decoded_column integerGrams directData pair0157 pair1016
    1016 pair_query1016.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair1016
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0157 pair1016
      2 26 17 30 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query0157.permutations pair_query1016.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0157 pair1016
        157 1016 42 2 8 11 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0157 pair_query1016
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 17 30 26
        130 2 8 24 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0151 ordered_query2036
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 30 17 26
        168 2 1 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0164 ordered_query1165
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 17 30 2
        168 2 23 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1759 ordered_query2012
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 30 17 2
        130 2 21 19 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1772 ordered_query1141
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
  · exact scalar030_01

theorem coefficient_0157_1068 :
    rowColumnCheck integerGrams directData pair0157 1068 = true := by
  apply row_decoded_column integerGrams directData pair0157 pair1068
    1068 pair_query1068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair1068
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0157 pair1068
      2 26 18 33 0
      0 0 0 0
      pair_query0157.permutations pair_query1068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0157 pair1068
        157 1068 42 2 8 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0157 pair_query1068
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 33 26
        2 1 2 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query2237
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 33 18 26
        40 2 8 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0167 ordered_query1232
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 18 33 2
        40 2 23 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1760 ordered_query2213
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 33 18 2
        2 1 23 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1775 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0932 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0157_1115 :
    rowColumnCheck integerGrams directData pair0157 1115 = true := by
  apply row_decoded_column integerGrams directData pair0157 pair1115
    1115 pair_query1115.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair1115
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0157 pair1115
      2 26 19 32 0
      0 0 0 0
      pair_query0157.permutations pair_query1115.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0157 pair1115
        157 1115 42 2 8 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0157 pair_query1115
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 19 32 26
        10 2 8 26 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0153 ordered_query2170
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 19 26
        32 1 2 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query1299
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 19 32 2
        32 1 23 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1761 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0932 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 32 19 2
        10 2 23 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1774 ordered_query1275
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0157_1850 :
    rowColumnCheck integerGrams directData pair0157 1850 = true := by
  apply row_decoded_column integerGrams directData pair0157 pair1850
    1850 pair_query1850.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair1850
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0157 pair1850
      2 26 38 45 0
      0 0 0 0
      pair_query0157.permutations pair_query1850.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0157 pair1850
        157 1850 42 2 8 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0157 pair_query1850
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 38 45 26
        129 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0172 ordered_query3041
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 45 38 26
        171 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0179 ordered_query2572
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 38 45 2
        171 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1780 ordered_query3017
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 45 38 2
        129 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1787 ordered_query2548
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0157_2095 :
    rowColumnCheck integerGrams directData pair0157 2095 = true := by
  apply row_decoded_column integerGrams directData pair0157 pair2095
    2095 pair_query2095.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair2095
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0157 pair2095
      2 26 48 55 0
      0 0 0 0
      pair_query0157.permutations pair_query2095.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0157 pair2095
        157 2095 42 2 8 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0157 pair_query2095
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 48 55 26
        145 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0182 ordered_query3711
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 55 48 26
        187 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0189 ordered_query3242
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 48 55 2
        187 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1790 ordered_query3687
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 55 48 2
        145 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1797 ordered_query3218
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0157_2240 :
    rowColumnCheck integerGrams directData pair0157 2240 = true := by
  apply row_decoded_column integerGrams directData pair0157 pair2240
    2240 pair_query2240.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0157 pair2240
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0157 pair2240
      2 26 58 65 0
      0 0 0 0
      pair_query0157.permutations pair_query2240.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0157 pair2240
        157 2240 42 2 8 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0157 pair_query2240
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 58 65 26
        144 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0192 ordered_query4381
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 65 58 26
        186 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0199 ordered_query3912
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 58 65 2
        186 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1800 ordered_query4357
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 65 58 2
        144 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1807 ordered_query3888
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0158_0158 :
    rowColumnCheck integerGrams directData pair0158 158 = true := by
  apply row_decoded_column integerGrams directData pair0158 pair0158
    158 pair_query0158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0158 pair0158
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0158 pair0158
      2 27 2 27 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0158.permutations pair_query0158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0158 pair0158
        158 158 174 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0158 pair_query0158
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 27 27
        0 0 2 27 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query1836
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 27 2 27
        174 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0161 ordered_query0161
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 2 27 2
        174 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1811 ordered_query1811
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 27 2 2
        0 0 27 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1836 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1811 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0158_0283 :
    rowColumnCheck integerGrams directData pair0158 283 = true := by
  apply row_decoded_column integerGrams directData pair0158 pair0283
    283 pair_query0283.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0158 pair0283
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0158 pair0283
      2 27 4 25 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0158.permutations pair_query0283.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0158 pair0283
        158 283 174 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0158 pair_query0283
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 4 25 27
        140 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0138 ordered_query1702
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 4 27
        34 1 2 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query0295
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 4 25 2
        34 1 14 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1813 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 25 4 2
        140 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1834 ordered_query0270
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0158_0346 :
    rowColumnCheck integerGrams directData pair0158 346 = true := by
  apply row_decoded_column integerGrams directData pair0158 pair0346
    346 pair_query0346.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0158 pair0346
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0158 pair0346
      2 27 5 26 0
      0 0 0 0
      pair_query0158.permutations pair_query0346.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0158 pair0346
        158 346 174 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0158 pair_query0346
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 5 26 27
        132 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0139 ordered_query1769
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 26 5 27
        42 2 8 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0160 ordered_query0362
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 5 26 2
        42 2 11 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1814 ordered_query1744
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 26 5 2
        132 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1835 ordered_query0337
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0158_0404 :
    rowColumnCheck integerGrams directData pair0158 404 = true := by
  apply row_decoded_column integerGrams directData pair0158 pair0404
    404 pair_query0404.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0158 pair0404
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0158 pair0404
      2 27 6 23 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0158.permutations pair_query0404.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0158 pair0404
        158 404 174 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0158 pair_query0404
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 23 27
        4 1 2 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query1568
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 23 6 27
        170 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0157 ordered_query0429
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 6 23 2
        170 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1815 ordered_query1543
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 23 6 2
        4 1 15 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1832 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0612 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0158_0465 :
    rowColumnCheck integerGrams directData pair0158 465 = true := by
  apply row_decoded_column integerGrams directData pair0158 pair0465
    465 pair_query0465.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0158 pair0465
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0158 pair0465
      2 27 7 24 0
      0 0 0 0
      pair_query0158.permutations pair_query0465.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0158 pair0465
        158 465 174 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0158 pair_query0465
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 7 24 27
        12 2 8 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0141 ordered_query1635
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 24 7 27
        162 2 8 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0158 ordered_query0496
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 7 24 2
        162 2 11 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1816 ordered_query1610
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 24 7 2
        12 2 12 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1833 ordered_query0471
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0158_0644 :
    rowColumnCheck integerGrams directData pair0158 644 = true := by
  apply row_decoded_column integerGrams directData pair0158 pair0644
    644 pair_query0644.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0158 pair0644
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0158 pair0644
      2 27 10 29 0
      0 0 0 0
      pair_query0158.permutations pair_query0644.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0158 pair0644
        158 644 174 3 0 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0158 pair_query0644
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 29 27
        68 1 2 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query1970
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 29 10 27
        234 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0163 ordered_query0697
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 10 29 2
        234 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1819 ordered_query1945
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 29 10 2
        68 1 25 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1838 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1012 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0158_0861 :
    rowColumnCheck integerGrams directData pair0158 861 = true := by
  apply row_decoded_column integerGrams directData pair0158 pair0861
    861 pair_query0861.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0158 pair0861
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0158 pair0861
      2 27 14 28 0
      0 0 0 0
      pair_query0158.permutations pair_query0861.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0158 pair0861
        158 861 174 3 0 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0158 pair_query0861
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 28 27
        64 1 2 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query1903
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 28 14 27
        238 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0162 ordered_query0965
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 14 28 2
        238 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1823 ordered_query1878
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 28 14 2
        64 1 35 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1837 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1412 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0158_1069 :
    rowColumnCheck integerGrams directData pair0158 1069 = true := by
  apply row_decoded_column integerGrams directData pair0158 pair1069
    1069 pair_query1069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0158 pair1069
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0158 pair1069
      2 27 18 34 0
      0 0 0 0
      pair_query0158.permutations pair_query1069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0158 pair1069
        158 1069 174 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0158 pair_query1069
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 34 27
        2 1 2 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query2305
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 34 18 27
        172 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0168 ordered_query1233
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 18 34 2
        172 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1827 ordered_query2280
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 34 18 2
        2 1 24 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1843 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0972 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0158_1162 :
    rowColumnCheck integerGrams directData pair0158 1162 = true := by
  apply row_decoded_column integerGrams directData pair0158 pair1162
    1162 pair_query1162.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0158 pair1162
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0158 pair1162
      2 27 20 32 0
      0 0 0 0
      pair_query0158.permutations pair_query1162.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0158 pair1162
        158 1162 174 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0158 pair_query1162
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 20 32 27
        142 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0154 ordered_query2171
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 20 27
        32 1 2 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query1367
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 20 32 2
        32 1 24 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1829 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0972 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 32 20 2
        142 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1841 ordered_query1342
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0159_0159 :
    rowColumnCheck integerGrams directData pair0159 159 = true := by
  apply row_decoded_column integerGrams directData pair0159 pair0159
    159 pair_query0159.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair0159
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0159 pair0159
      2 28 2 28 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0159.permutations pair_query0159.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0159 pair0159
        159 159 238 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0159 pair_query0159
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 28 28
        0 0 2 28 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query1904
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 28 2 28
        238 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0162 ordered_query0162
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 2 28 2
        238 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1878 ordered_query1878
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 28 2 2
        0 0 28 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1904 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1878 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0159_0410 :
    rowColumnCheck integerGrams directData pair0159 410 = true := by
  apply row_decoded_column integerGrams directData pair0159 pair0410
    410 pair_query0410.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair0410
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0159 pair0410
      2 28 6 29 0
      0 0 0 0
      pair_query0159.permutations pair_query0410.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0159 pair0410
        159 410 238 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0159 pair_query0410
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 29 28
        4 1 2 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query1971
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 29 6 28
        234 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0163 ordered_query0430
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 6 29 2
        234 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1882 ordered_query1945
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 29 6 2
        4 1 25 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1905 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1012 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0159_0525 :
    rowColumnCheck integerGrams directData pair0159 525 = true := by
  apply row_decoded_column integerGrams directData pair0159 pair0525
    525 pair_query0525.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair0525
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0159 pair0525
      2 28 8 25 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0159.permutations pair_query0525.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0159 pair0525
        159 525 238 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0159 pair_query0525
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 8 25 28
        204 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0142 ordered_query1703
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 8 28
        34 1 2 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query0564
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 8 25 2
        34 1 15 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1884 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0612 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 25 8 2
        204 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1901 ordered_query0538
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0159_0584 :
    rowColumnCheck integerGrams directData pair0159 584 = true := by
  apply row_decoded_column integerGrams directData pair0159 pair0584
    584 pair_query0584.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair0584
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0159 pair0584
      2 28 9 26 0
      0 0 0 0
      pair_query0159.permutations pair_query0584.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0159 pair0584
        159 584 238 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0159 pair_query0584
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 9 26 28
        196 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0143 ordered_query1770
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 26 9 28
        42 2 8 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0160 ordered_query0631
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 9 26 2
        42 2 12 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1885 ordered_query1744
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 26 9 2
        196 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1902 ordered_query0605
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0159_0638 :
    rowColumnCheck integerGrams directData pair0159 638 = true := by
  apply row_decoded_column integerGrams directData pair0159 pair0638
    638 pair_query0638.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair0638
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0159 pair0638
      2 28 10 23 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0159.permutations pair_query0638.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0159 pair0638
        159 638 238 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0159 pair_query0638
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 23 28
        68 1 2 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query1569
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 23 10 28
        170 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0157 ordered_query0698
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 10 23 2
        170 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1886 ordered_query1543
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 23 10 2
        68 1 15 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1899 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0612 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0159_0695 :
    rowColumnCheck integerGrams directData pair0159 695 = true := by
  apply row_decoded_column integerGrams directData pair0159 pair0695
    695 pair_query0695.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair0695
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0159 pair0695
      2 28 11 24 0
      0 0 0 0
      pair_query0159.permutations pair_query0695.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0159 pair0695
        159 695 238 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0159 pair_query0695
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 11 24 28
        76 2 8 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0145 ordered_query1636
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 24 11 28
        162 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0158 ordered_query0765
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 11 24 2
        162 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1887 ordered_query1610
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 24 11 2
        76 2 12 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1900 ordered_query0739
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0159_0860 :
    rowColumnCheck integerGrams directData pair0159 860 = true := by
  apply row_decoded_column integerGrams directData pair0159 pair0860
    860 pair_query0860.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair0860
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0159 pair0860
      2 28 14 27 0
      0 0 0 0
      pair_query0159.permutations pair_query0860.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0159 pair0860
        159 860 238 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0159 pair_query0860
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 27 28
        64 1 2 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query1837
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 27 14 28
        174 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0161 ordered_query0966
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 14 27 2
        174 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1890 ordered_query1811
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 27 14 2
        64 1 25 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1903 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1012 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0159_1070 :
    rowColumnCheck integerGrams directData pair0159 1070 = true := by
  apply row_decoded_column integerGrams directData pair0159 pair1070
    1070 pair_query1070.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair1070
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0159 pair1070
      2 28 18 35 0
      0 0 0 0
      pair_query0159.permutations pair_query1070.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0159 pair1070
        159 1070 238 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0159 pair_query1070
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 35 28
        2 1 2 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query2373
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 35 18 28
        236 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0169 ordered_query1234
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 18 35 2
        236 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1894 ordered_query2347
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 35 18 2
        2 1 25 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1911 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1012 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0159_1208 :
    rowColumnCheck integerGrams directData pair0159 1208 = true := by
  apply row_decoded_column integerGrams directData pair0159 pair1208
    1208 pair_query1208.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0159 pair1208
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0159 pair1208
      2 28 21 32 0
      0 0 0 0
      pair_query0159.permutations pair_query1208.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0159 pair1208
        159 1208 238 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0159 pair_query1208
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 21 32 28
        206 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0155 ordered_query2172
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 21 28
        32 1 2 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query1435
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 21 32 2
        32 1 25 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1897 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 32 21 2
        206 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1908 ordered_query1409
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0160_0160 :
    rowColumnCheck integerGrams directData pair0160 160 = true := by
  apply row_decoded_column integerGrams directData pair0160 pair0160
    160 pair_query0160.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0160 pair0160
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0160 pair0160
      2 29 2 29 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0160.permutations pair_query0160.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0160 pair0160
        160 160 234 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0160 pair_query0160
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 29 29
        0 0 2 29 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query1972
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 29 2 29
        234 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0163 ordered_query0163
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 2 29 2
        234 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1945 ordered_query1945
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 29 2 2
        0 0 29 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1972 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1945 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0160_0409 :
    rowColumnCheck integerGrams directData pair0160 409 = true := by
  apply row_decoded_column integerGrams directData pair0160 pair0409
    409 pair_query0409.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0160 pair0409
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0160 pair0409
      2 29 6 28 0
      0 0 0 0
      pair_query0160.permutations pair_query0409.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0160 pair0409
        160 409 234 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0160 pair_query0409
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 28 29
        4 1 2 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query1905
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 28 6 29
        238 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0162 ordered_query0431
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 6 28 2
        238 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1949 ordered_query1878
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 28 6 2
        4 1 35 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1971 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1412 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0160_0642 :
    rowColumnCheck integerGrams directData pair0160 642 = true := by
  apply row_decoded_column integerGrams directData pair0160 pair0642
    642 pair_query0642.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0160 pair0642
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0160 pair0642
      2 29 10 27 0
      0 0 0 0
      pair_query0160.permutations pair_query0642.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0160 pair0642
        160 642 234 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0160 pair_query0642
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 27 29
        68 1 2 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query1838
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 27 10 29
        174 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0161 ordered_query0699
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 10 27 2
        174 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1953 ordered_query1811
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 27 10 2
        68 1 35 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1970 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1412 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0160_0751 :
    rowColumnCheck integerGrams directData pair0160 751 = true := by
  apply row_decoded_column integerGrams directData pair0160 pair0751
    751 pair_query0751.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0160 pair0751
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0160 pair0751
      2 29 12 25 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0160.permutations pair_query0751.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0160 pair0751
        160 751 234 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0160 pair_query0751
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 12 25 29
        200 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0146 ordered_query1704
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 12 29
        34 1 2 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query0833
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 12 25 2
        34 1 16 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1955 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0652 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 25 12 2
        200 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1968 ordered_query0806
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0160_0806 :
    rowColumnCheck integerGrams directData pair0160 806 = true := by
  apply row_decoded_column integerGrams directData pair0160 pair0806
    806 pair_query0806.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0160 pair0806
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0160 pair0806
      2 29 13 26 0
      0 0 0 0
      pair_query0160.permutations pair_query0806.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0160 pair0806
        160 806 234 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0160 pair_query0806
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 13 26 29
        192 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0147 ordered_query1771
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 26 13 29
        42 2 8 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0160 ordered_query0900
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 13 26 2
        42 2 13 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1956 ordered_query1744
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 26 13 2
        192 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1969 ordered_query0873
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0160_0856 :
    rowColumnCheck integerGrams directData pair0160 856 = true := by
  apply row_decoded_column integerGrams directData pair0160 pair0856
    856 pair_query0856.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0160 pair0856
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0160 pair0856
      2 29 14 23 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0160.permutations pair_query0856.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0160 pair0856
        160 856 234 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0160 pair_query0856
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 23 29
        64 1 2 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query1570
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 23 14 29
        170 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0157 ordered_query0967
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 14 23 2
        170 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1957 ordered_query1543
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 23 14 2
        64 1 15 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1966 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0612 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0160_0909 :
    rowColumnCheck integerGrams directData pair0160 909 = true := by
  apply row_decoded_column integerGrams directData pair0160 pair0909
    909 pair_query0909.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0160 pair0909
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0160 pair0909
      2 29 15 24 0
      0 0 0 0
      pair_query0160.permutations pair_query0909.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0160 pair0909
        160 909 234 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0160 pair_query0909
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 15 24 29
        72 2 8 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0149 ordered_query1637
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 24 15 29
        162 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0158 ordered_query1034
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 15 24 2
        162 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1958 ordered_query1610
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 24 15 2
        72 2 12 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1967 ordered_query1007
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0160_1071 :
    rowColumnCheck integerGrams directData pair0160 1071 = true := by
  apply row_decoded_column integerGrams directData pair0160 pair1071
    1071 pair_query1071.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0160 pair1071
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0160 pair1071
      2 29 18 36 0
      0 0 0 0
      pair_query0160.permutations pair_query1071.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0160 pair1071
        160 1071 234 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0160 pair_query1071
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 36 29
        2 1 2 36 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query2441
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 36 18 29
        232 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0170 ordered_query1235
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 18 36 2
        232 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1961 ordered_query2414
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 36 18 2
        2 1 26 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1979 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1052 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0160_1253 :
    rowColumnCheck integerGrams directData pair0160 1253 = true := by
  apply row_decoded_column integerGrams directData pair0160 pair1253
    1253 pair_query1253.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0160 pair1253
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0160 pair1253
      2 29 22 32 0
      0 0 0 0
      pair_query0160.permutations pair_query1253.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0160 pair1253
        160 1253 234 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0160 pair_query1253
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 22 32 29
        202 3 0 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0156 ordered_query2173
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 22 29
        32 1 2 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query1503
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 22 32 2
        32 1 26 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1965 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 32 22 2
        202 3 15 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1975 ordered_query1476
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0161_0032 :
    rowColumnCheck integerGrams directData pair0161 32 = true := by
  apply row_decoded_column integerGrams directData pair0161 pair0032
    32 pair_query0032.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair0032
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0161 pair0032
      2 30 0 32 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query0161.permutations pair_query0032.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0161 pair0032
        161 32 168 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query0161 pair_query0032
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 32 30
        136 1 10 16 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query0134 ordered_query2174
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0416 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 0 30
        32 1 2 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query0166 ordered_query0030
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 0 32 2
        32 1 10 12 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query2010 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 32 0 2
        136 1 6 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query2042 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0240 (by decide +kernel))
  · exact scalar030_05

theorem coefficient_0161_0099 :
    rowColumnCheck integerGrams directData pair0161 99 = true := by
  apply row_decoded_column integerGrams directData pair0161 pair0099
    99 pair_query0099.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair0099
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0161 pair0099
      2 30 1 33 0
      0 0 0 0
      pair_query0161.permutations pair_query0099.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0161 pair0099
        161 99 168 2 1 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0161 pair_query0099
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 33 30
        128 1 20 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0135 ordered_query2241
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0816 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 33 1 30
        40 2 8 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0167 ordered_query0097
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 1 33 2
        40 2 10 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2011 ordered_query2213
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 33 1 2
        128 1 6 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2043 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0270 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0161_0161 :
    rowColumnCheck integerGrams directData pair0161 161 = true := by
  apply row_decoded_column integerGrams directData pair0161 pair0161
    161 pair_query0161.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair0161
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0161 pair0161
      2 30 2 30 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query0161.permutations pair_query0161.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0161 pair0161
        161 161 168 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query0161 pair_query0161
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 30 30
        0 0 2 30 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0136 ordered_query2040
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 30 2 30
        168 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0164 ordered_query0164
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 2 30 2
        168 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query2012 ordered_query2012
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 30 2 2
        0 0 30 2 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query2040 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2012 (by decide +kernel))
  · exact scalar030_07

theorem coefficient_0161_0226 :
    rowColumnCheck integerGrams directData pair0161 226 = true := by
  apply row_decoded_column integerGrams directData pair0161 pair0226
    226 pair_query0226.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair0226
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0161 pair0226
      2 30 3 31 0
      0 0 0 0
      pair_query0161.permutations pair_query0226.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0161 pair0226
        161 226 168 2 1 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0161 pair_query0226
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 31 30
        8 1 20 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0137 ordered_query2107
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0816 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 31 3 30
        160 2 8 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0165 ordered_query0231
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 3 31 2
        160 2 10 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2013 ordered_query2079
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 31 3 2
        8 1 6 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2041 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0270 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0161_0415 :
    rowColumnCheck integerGrams directData pair0161 415 = true := by
  apply row_decoded_column integerGrams directData pair0161 pair0415
    415 pair_query0415.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair0415
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0161 pair0415
      2 30 6 34 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0161.permutations pair_query0415.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0161 pair0415
        161 415 168 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0161 pair_query0415
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 34 30
        4 1 2 16 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query2308
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 34 6 30
        172 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0168 ordered_query0432
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 6 34 2
        172 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2016 ordered_query2280
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 34 6 2
        4 1 6 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2044 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0252 (by decide +kernel))
  · exact scalar063_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0161_0650 :
    rowColumnCheck integerGrams directData pair0161 650 = true := by
  apply row_decoded_column integerGrams directData pair0161 pair0650
    650 pair_query0650.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair0650
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0161 pair0650
      2 30 10 35 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0161.permutations pair_query0650.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0161 pair0650
        161 650 168 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0161 pair_query0650
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 35 30
        68 1 2 16 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query2375
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 35 10 30
        236 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0169 ordered_query0700
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 10 35 2
        236 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2020 ordered_query2347
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 35 10 2
        68 1 6 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2045 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0252 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0161_0869 :
    rowColumnCheck integerGrams directData pair0161 869 = true := by
  apply row_decoded_column integerGrams directData pair0161 pair0869
    869 pair_query0869.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair0869
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0161 pair0869
      2 30 14 36 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0161.permutations pair_query0869.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0161 pair0869
        161 869 168 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0161 pair_query0869
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 36 30
        64 1 2 16 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query2442
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 36 14 30
        232 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0170 ordered_query0968
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 14 36 2
        232 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2024 ordered_query2414
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 36 14 2
        64 1 6 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2046 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0252 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0161_0961 :
    rowColumnCheck integerGrams directData pair0161 961 = true := by
  apply row_decoded_column integerGrams directData pair0161 pair0961
    961 pair_query0961.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair0961
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0161 pair0961
      2 30 16 25 0
      0 0 0 0
      pair_query0161.permutations pair_query0961.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0161 pair0961
        161 961 168 2 1 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0161 pair_query0961
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 16 25 30
        138 2 1 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0150 ordered_query1705
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 16 30
        34 1 2 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query1102
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 16 25 2
        34 1 30 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2026 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 25 16 2
        138 2 24 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2035 ordered_query1074
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0161_1012 :
    rowColumnCheck integerGrams directData pair0161 1012 = true := by
  apply row_decoded_column integerGrams directData pair0161 pair1012
    1012 pair_query1012.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair1012
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0161 pair1012
      2 30 17 26 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0161.permutations pair_query1012.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0161 pair1012
        161 1012 168 2 1 13 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0161 pair_query1012
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 17 26 30
        130 2 8 21 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0151 ordered_query1772
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 26 17 30
        42 2 8 21 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0160 ordered_query1169
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 17 26 2
        42 2 24 19 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2027 ordered_query1744
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 26 17 2
        130 2 24 19 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2036 ordered_query1141
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0161_1058 :
    rowColumnCheck integerGrams directData pair0161 1058 = true := by
  apply row_decoded_column integerGrams directData pair0161 pair1058
    1058 pair_query1058.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair1058
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0161 pair1058
      2 30 18 23 0
      0 0 0 0
      pair_query0161.permutations pair_query1058.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0161 pair1058
        161 1058 168 2 1 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0161 pair_query1058
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 23 30
        2 1 2 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query1571
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 23 18 30
        170 2 1 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0157 ordered_query1236
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 18 23 2
        170 2 24 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2028 ordered_query1543
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 23 18 2
        2 1 30 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2033 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1212 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0161_1107 :
    rowColumnCheck integerGrams directData pair0161 1107 = true := by
  apply row_decoded_column integerGrams directData pair0161 pair1107
    1107 pair_query1107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair1107
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0161 pair1107
      2 30 19 24 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0161.permutations pair_query1107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0161 pair1107
        161 1107 168 2 1 12 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0161 pair_query1107
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 19 24 30
        10 2 8 21 28
        1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0153 ordered_query1638
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 24 19 30
        162 2 8 21 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0158 ordered_query1303
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 19 24 2
        162 2 24 19 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2029 ordered_query1610
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 24 19 2
        10 2 24 19 28
        1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2034 ordered_query1275
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0161_1879 :
    rowColumnCheck integerGrams directData pair0161 1879 = true := by
  apply row_decoded_column integerGrams directData pair0161 pair1879
    1879 pair_query1879.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair1879
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0161 pair1879
      2 30 39 46 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0161.permutations pair_query1879.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0161 pair1879
        161 1879 168 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0161 pair_query1879
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 46 30
        1 1 2 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query3112
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 46 39 30
        169 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0180 ordered_query2643
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 39 46 2
        169 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2049 ordered_query3084
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 46 39 2
        1 1 9 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2056 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0372 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0161_2114 :
    rowColumnCheck integerGrams directData pair0161 2114 = true := by
  apply row_decoded_column integerGrams directData pair0161 pair2114
    2114 pair_query2114.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair2114
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0161 pair2114
      2 30 49 56 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0161.permutations pair_query2114.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0161 pair2114
        161 2114 168 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0161 pair_query2114
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 56 30
        17 1 2 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query3782
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 56 49 30
        185 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0190 ordered_query3313
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 49 56 2
        185 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2059 ordered_query3754
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 56 49 2
        17 1 9 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2066 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0372 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0161_2249 :
    rowColumnCheck integerGrams directData pair0161 2249 = true := by
  apply row_decoded_column integerGrams directData pair0161 pair2249
    2249 pair_query2249.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0161 pair2249
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0161 pair2249
      2 30 59 66 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0161.permutations pair_query2249.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0161 pair2249
        161 2249 168 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0161 pair_query2249
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 66 30
        16 1 2 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query4452
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 66 59 30
        184 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0200 ordered_query3983
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 59 66 2
        184 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2069 ordered_query4424
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 66 59 2
        16 1 9 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2076 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0372 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0162_0033 :
    rowColumnCheck integerGrams directData pair0162 33 = true := by
  apply row_decoded_column integerGrams directData pair0162 pair0033
    33 pair_query0033.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair0033
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0162 pair0033
      2 31 0 33 0
      0 0 0 0
      pair_query0162.permutations pair_query0033.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0162 pair0033
        162 33 160 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0162 pair_query0033
        holo_map160 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 33 31
        136 1 10 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0134 ordered_query2242
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 33 0 31
        40 2 8 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0167 ordered_query0031
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 0 33 2
        40 2 17 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2077 ordered_query2213
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 33 0 2
        136 1 26 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2110 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1040 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0162_0098 :
    rowColumnCheck integerGrams directData pair0162 98 = true := by
  apply row_decoded_column integerGrams directData pair0162 pair0098
    98 pair_query0098.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair0098
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0162 pair0098
      2 31 1 32 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0162.permutations pair_query0098.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0162 pair0098
        162 98 160 2 8 9 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0162 pair_query0098
        holo_map160 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 32 31
        128 1 20 26 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0135 ordered_query2175
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0826 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 1 31
        32 1 2 1 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query0098
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 1 32 2
        32 1 11 12 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query2078 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0452 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 32 1 2
        128 1 36 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2109 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1470 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0162_0162 :
    rowColumnCheck integerGrams directData pair0162 162 = true := by
  apply row_decoded_column integerGrams directData pair0162 pair0162
    162 pair_query0162.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair0162
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0162 pair0162
      2 31 2 31 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0162.permutations pair_query0162.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0162 pair0162
        162 162 160 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0162 pair_query0162
        holo_map160 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 31 31
        0 0 2 31 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query2108
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 31 2 31
        160 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0165 ordered_query0165
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 2 31 2
        160 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query2079 ordered_query2079
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 31 2 2
        0 0 31 2 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2108 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2079 (by decide +kernel))
  · exact scalar047_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0162_0225 :
    rowColumnCheck integerGrams directData pair0162 225 = true := by
  apply row_decoded_column integerGrams directData pair0162 pair0225
    225 pair_query0225.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair0225
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0162 pair0225
      2 31 3 30 0
      0 0 0 0
      pair_query0162.permutations pair_query0225.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0162 pair0225
        162 225 160 2 8 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0162 pair_query0225
        holo_map160 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 30 31
        8 1 20 6 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0137 ordered_query2041
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0806 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 30 3 31
        168 2 1 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0164 ordered_query0232
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 3 30 2
        168 2 18 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2080 ordered_query2012
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 30 3 2
        8 1 16 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2107 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0670 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0162_0475 :
    rowColumnCheck integerGrams directData pair0162 475 = true := by
  apply row_decoded_column integerGrams directData pair0162 pair0475
    475 pair_query0475.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair0475
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0162 pair0475
      2 31 7 34 0
      0 0 0 0
      pair_query0162.permutations pair_query0475.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0162 pair0475
        162 475 160 2 8 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0162 pair_query0475
        holo_map160 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 7 34 31
        12 2 8 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0141 ordered_query2309
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 34 7 31
        172 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0168 ordered_query0500
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 7 34 2
        172 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2084 ordered_query2280
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 34 7 2
        12 2 4 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2111 ordered_query0471
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0131 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0162_0706 :
    rowColumnCheck integerGrams directData pair0162 706 = true := by
  apply row_decoded_column integerGrams directData pair0162 pair0706
    706 pair_query0706.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair0706
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0162 pair0706
      2 31 11 35 0
      0 0 0 0
      pair_query0162.permutations pair_query0706.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0162 pair0706
        162 706 160 2 8 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0162 pair_query0706
        holo_map160 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 11 35 31
        76 2 8 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0145 ordered_query2376
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 35 11 31
        236 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0169 ordered_query0768
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 11 35 2
        236 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2088 ordered_query2347
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 35 11 2
        76 2 4 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2112 ordered_query0739
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0131 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0162_0921 :
    rowColumnCheck integerGrams directData pair0162 921 = true := by
  apply row_decoded_column integerGrams directData pair0162 pair0921
    921 pair_query0921.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair0921
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0162 pair0921
      2 31 15 36 0
      0 0 0 0
      pair_query0162.permutations pair_query0921.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0162 pair0921
        162 921 160 2 8 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0162 pair_query0921
        holo_map160 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 15 36 31
        72 2 8 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0149 ordered_query2443
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 36 15 31
        232 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0170 ordered_query1036
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 15 36 2
        232 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2092 ordered_query2414
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 36 15 2
        72 2 4 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2113 ordered_query1007
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0131 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0162_0962 :
    rowColumnCheck integerGrams directData pair0162 962 = true := by
  apply row_decoded_column integerGrams directData pair0162 pair0962
    962 pair_query0962.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair0962
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0162 pair0962
      2 31 16 26 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0162.permutations pair_query0962.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0162 pair0962
        162 962 160 2 8 11 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0162 pair_query0962
        holo_map160 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 16 26 31
        138 2 1 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0150 ordered_query1773
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 26 16 31
        42 2 8 20 28
        1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0160 ordered_query1103
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 16 26 2
        42 2 25 19 28
        (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query2093 ordered_query1744
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 26 16 2
        138 2 26 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2103 ordered_query1074
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0162_1011 :
    rowColumnCheck integerGrams directData pair0162 1011 = true := by
  apply row_decoded_column integerGrams directData pair0162 pair1011
    1011 pair_query1011.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair1011
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0162 pair1011
      2 31 17 25 0
      0 0 0 0
      pair_query0162.permutations pair_query1011.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0162 pair1011
        162 1011 160 2 8 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0162 pair_query1011
        holo_map160 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 17 25 31
        130 2 8 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0151 ordered_query1706
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 17 31
        34 1 2 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query1170
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 17 25 2
        34 1 31 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2094 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 25 17 2
        130 2 27 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2102 ordered_query1141
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0162_1059 :
    rowColumnCheck integerGrams directData pair0162 1059 = true := by
  apply row_decoded_column integerGrams directData pair0162 pair1059
    1059 pair_query1059.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair1059
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0162 pair1059
      2 31 18 24 0
      0 0 0 0
      pair_query0162.permutations pair_query1059.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0162 pair1059
        162 1059 160 2 8 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0162 pair_query1059
        holo_map160 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 24 31
        2 1 2 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query1639
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 24 18 31
        162 2 8 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0158 ordered_query1237
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 18 24 2
        162 2 27 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2095 ordered_query1610
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 24 18 2
        2 1 31 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2101 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1252 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0162_1106 :
    rowColumnCheck integerGrams directData pair0162 1106 = true := by
  apply row_decoded_column integerGrams directData pair0162 pair1106
    1106 pair_query1106.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair1106
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0162 pair1106
      2 31 19 23 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query0162.permutations pair_query1106.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0162 pair1106
        162 1106 160 2 8 10 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0162 pair_query1106
        holo_map160 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 19 23 31
        10 2 8 20 28
        1 1 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0153 ordered_query1572
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 23 19 31
        170 2 1 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0157 ordered_query1304
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 19 23 2
        170 2 26 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2096 ordered_query1543
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 23 19 2
        10 2 25 19 28
        1 1 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query2100 ordered_query1275
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
  · exact scalar030_01

theorem coefficient_0162_1906 :
    rowColumnCheck integerGrams directData pair0162 1906 = true := by
  apply row_decoded_column integerGrams directData pair0162 pair1906
    1906 pair_query1906.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair1906
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0162 pair1906
      2 31 40 46 0
      0 0 0 0
      pair_query0162.permutations pair_query1906.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0162 pair1906
        162 1906 160 2 8 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0162 pair_query1906
        holo_map160 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 40 46 31
        9 2 8 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0174 ordered_query3113
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 46 40 31
        169 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0180 ordered_query2711
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 40 46 2
        169 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2117 ordered_query3084
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 46 40 2
        9 2 7 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2123 ordered_query2682
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0162_2131 :
    rowColumnCheck integerGrams directData pair0162 2131 = true := by
  apply row_decoded_column integerGrams directData pair0162 pair2131
    2131 pair_query2131.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair2131
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0162 pair2131
      2 31 50 56 0
      0 0 0 0
      pair_query0162.permutations pair_query2131.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0162 pair2131
        162 2131 160 2 8 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0162 pair_query2131
        holo_map160 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 50 56 31
        25 2 8 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0184 ordered_query3783
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 56 50 31
        185 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0190 ordered_query3381
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 50 56 2
        185 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2127 ordered_query3754
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 56 50 2
        25 2 7 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2133 ordered_query3352
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0162_2256 :
    rowColumnCheck integerGrams directData pair0162 2256 = true := by
  apply row_decoded_column integerGrams directData pair0162 pair2256
    2256 pair_query2256.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0162 pair2256
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0162 pair2256
      2 31 60 66 0
      0 0 0 0
      pair_query0162.permutations pair_query2256.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0162 pair2256
        162 2256 160 2 8 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0162 pair_query2256
        holo_map160 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 60 66 31
        24 2 8 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0194 ordered_query4453
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 66 60 31
        184 3 0 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0200 ordered_query4051
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 60 66 2
        184 3 3 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2137 ordered_query4424
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 66 60 2
        24 2 7 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2143 ordered_query4022
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0163_0030 :
    rowColumnCheck integerGrams directData pair0163 30 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair0030
    30 pair_query0030.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair0030
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair0030
      2 32 0 30 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0163.permutations pair_query0030.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair0030
        163 30 32 1 2 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query0030
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 30 32
        136 1 10 6 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0134 ordered_query2042
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 30 0 32
        168 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0164 ordered_query0032
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 0 30 2
        168 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query2144 ordered_query2012
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 30 0 2
        136 1 16 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query2174 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0640 (by decide +kernel))
  · exact scalar057_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0163_0097 :
    rowColumnCheck integerGrams directData pair0163 97 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair0097
    97 pair_query0097.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair0097
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair0097
      2 32 1 31 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0163.permutations pair_query0097.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair0097
        163 97 32 1 2 1 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query0097
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 31 32
        128 1 20 36 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0135 ordered_query2109
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0836 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 31 1 32
        160 2 8 9 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0165 ordered_query0099
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 1 31 2
        160 2 18 19 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query2145 ordered_query2079
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 31 1 2
        128 1 26 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2175 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1070 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0163_0163 :
    rowColumnCheck integerGrams directData pair0163 163 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair0163
    163 pair_query0163.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair0163
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair0163
      2 32 2 32 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0163.permutations pair_query0163.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair0163
        163 163 32 1 2 2 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query0163
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 32 32
        0 0 2 32 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query2176
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 2 32
        32 1 2 2 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query0166
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 2 32 2
        32 1 12 12 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query2146 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 32 2 2
        0 0 32 2 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query2176 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2146 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0163_0228 :
    rowColumnCheck integerGrams directData pair0163 228 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair0228
    228 pair_query0228.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair0228
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair0228
      2 32 3 33 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0163.permutations pair_query0228.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair0228
        163 228 32 1 2 3 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query0228
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 33 32
        8 1 20 36 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0137 ordered_query2243
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0836 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 33 3 32
        40 2 8 9 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0167 ordered_query0233
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 3 33 2
        40 2 18 19 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query2147 ordered_query2213
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 33 3 2
        8 1 26 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2177 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1070 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0163_0292 :
    rowColumnCheck integerGrams directData pair0163 292 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair0292
    292 pair_query0292.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair0292
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair0292
      2 32 4 34 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0163.permutations pair_query0292.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair0292
        163 292 32 1 2 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query0292
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 4 34 32
        140 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0138 ordered_query2310
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 34 4 32
        172 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0168 ordered_query0300
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 4 34 2
        172 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2148 ordered_query2280
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 34 4 2
        140 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2178 ordered_query0270
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0163_0535 :
    rowColumnCheck integerGrams directData pair0163 535 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair0535
    535 pair_query0535.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair0535
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair0535
      2 32 8 35 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0163.permutations pair_query0535.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair0535
        163 535 32 1 2 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query0535
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 8 35 32
        204 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0142 ordered_query2377
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 35 8 32
        236 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0169 ordered_query0568
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 8 35 2
        236 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2152 ordered_query2347
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 35 8 2
        204 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2179 ordered_query0538
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0163_0762 :
    rowColumnCheck integerGrams directData pair0163 762 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair0762
    762 pair_query0762.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair0762
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair0762
      2 32 12 36 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0163.permutations pair_query0762.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair0762
        163 762 32 1 2 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query0762
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 12 36 32
        200 2 1 13 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0146 ordered_query2444
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 36 12 32
        232 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0170 ordered_query0836
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 12 36 2
        232 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2156 ordered_query2414
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 36 12 2
        200 2 4 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2180 ordered_query0806
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0122 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0163_0959 :
    rowColumnCheck integerGrams directData pair0163 959 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair0959
    959 pair_query0959.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair0959
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair0959
      2 32 16 23 0
      0 0 0 0
      pair_query0163.permutations pair_query0959.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair0959
        163 959 32 1 2 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query0959
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 16 23 32
        138 2 1 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0150 ordered_query1573
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 23 16 32
        170 2 1 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0157 ordered_query1104
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 16 23 2
        170 2 25 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2160 ordered_query1543
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 23 16 2
        138 2 25 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2167 ordered_query1074
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0163_1010 :
    rowColumnCheck integerGrams directData pair0163 1010 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair1010
    1010 pair_query1010.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair1010
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair1010
      2 32 17 24 0
      0 0 0 0
      pair_query0163.permutations pair_query1010.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair1010
        163 1010 32 1 2 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query1010
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 17 24 32
        130 2 8 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0151 ordered_query1640
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 24 17 32
        162 2 8 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0158 ordered_query1171
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 17 24 2
        162 2 26 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2161 ordered_query1610
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 24 17 2
        130 2 26 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2168 ordered_query1141
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0163_1060 :
    rowColumnCheck integerGrams directData pair0163 1060 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair1060
    1060 pair_query1060.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair1060
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair1060
      2 32 18 25 0
      0 0 0 0
      pair_query0163.permutations pair_query1060.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair1060
        163 1060 32 1 2 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query1060
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 25 32
        2 1 2 22 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query1707
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 18 32
        34 1 2 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query1238
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 18 25 2
        34 1 32 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2162 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 25 18 2
        2 1 32 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2169 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1292 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0163_1109 :
    rowColumnCheck integerGrams directData pair0163 1109 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair1109
    1109 pair_query1109.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair1109
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair1109
      2 32 19 26 0
      0 0 0 0
      pair_query0163.permutations pair_query1109.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair1109
        163 1109 32 1 2 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query1109
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 19 26 32
        10 2 8 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0153 ordered_query1774
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 26 19 32
        42 2 8 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0160 ordered_query1305
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 19 26 2
        42 2 26 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2163 ordered_query1744
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 26 19 2
        10 2 26 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2170 ordered_query1275
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0163_1157 :
    rowColumnCheck integerGrams directData pair0163 1157 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair1157
    1157 pair_query1157.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair1157
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair1157
      2 32 20 27 0
      0 0 0 0
      pair_query0163.permutations pair_query1157.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair1157
        163 1157 32 1 2 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query1157
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 20 27 32
        142 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0154 ordered_query1841
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 27 20 32
        174 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0161 ordered_query1372
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 20 27 2
        174 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2164 ordered_query1811
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 27 20 2
        142 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2171 ordered_query1342
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0163_1204 :
    rowColumnCheck integerGrams directData pair0163 1204 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair1204
    1204 pair_query1204.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair1204
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair1204
      2 32 21 28 0
      0 0 0 0
      pair_query0163.permutations pair_query1204.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair1204
        163 1204 32 1 2 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query1204
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 21 28 32
        206 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0155 ordered_query1908
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 28 21 32
        238 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0162 ordered_query1439
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 21 28 2
        238 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2165 ordered_query1878
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 28 21 2
        206 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2172 ordered_query1409
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0163_1250 :
    rowColumnCheck integerGrams directData pair0163 1250 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair1250
    1250 pair_query1250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair1250
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair1250
      2 32 22 29 0
      0 0 0 0
      pair_query0163.permutations pair_query1250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair1250
        163 1250 32 1 2 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query1250
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 22 29 32
        202 3 0 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0156 ordered_query1975
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 29 22 32
        234 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0163 ordered_query1506
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 22 29 2
        234 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2166 ordered_query1945
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 29 22 2
        202 3 16 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2173 ordered_query1476
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0163_1822 :
    rowColumnCheck integerGrams directData pair0163 1822 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair1822
    1822 pair_query1822.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair1822
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair1822
      2 32 37 46 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0163.permutations pair_query1822.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair1822
        163 1822 32 1 2 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query1822
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 46 32
        137 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0171 ordered_query3114
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 46 37 32
        169 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0180 ordered_query2511
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 37 46 2
        169 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2181 ordered_query3084
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 46 37 2
        137 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2190 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0163_2003 :
    rowColumnCheck integerGrams directData pair0163 2003 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair2003
    2003 pair_query2003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair2003
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair2003
      2 32 44 45 0
      0 0 0 0
      pair_query0163.permutations pair_query2003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair2003
        163 2003 32 1 2 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query2003
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 44 45 32
        139 3 0 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0178 ordered_query3047
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 45 44 32
        171 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0179 ordered_query2980
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 44 45 2
        171 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2188 ordered_query3017
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 45 44 2
        139 3 6 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2189 ordered_query2950
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0163_2077 :
    rowColumnCheck integerGrams directData pair0163 2077 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair2077
    2077 pair_query2077.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair2077
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair2077
      2 32 47 56 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0163.permutations pair_query2077.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair2077
        163 2077 32 1 2 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query2077
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 56 32
        153 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0181 ordered_query3784
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 56 47 32
        185 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0190 ordered_query3181
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 47 56 2
        185 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2191 ordered_query3754
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 56 47 2
        153 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2200 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0163_2188 :
    rowColumnCheck integerGrams directData pair0163 2188 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair2188
    2188 pair_query2188.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair2188
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair2188
      2 32 54 55 0
      0 0 0 0
      pair_query0163.permutations pair_query2188.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair2188
        163 2188 32 1 2 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query2188
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 54 55 32
        155 3 0 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0188 ordered_query3717
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 55 54 32
        187 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0189 ordered_query3650
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 54 55 2
        187 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2198 ordered_query3687
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 55 54 2
        155 3 6 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2199 ordered_query3620
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0163_2232 :
    rowColumnCheck integerGrams directData pair0163 2232 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair2232
    2232 pair_query2232.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair2232
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair2232
      2 32 57 66 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0163.permutations pair_query2232.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair2232
        163 2232 32 1 2 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query2232
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 66 32
        152 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0191 ordered_query4454
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 66 57 32
        184 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0200 ordered_query3851
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 57 66 2
        184 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2201 ordered_query4424
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 66 57 2
        152 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2210 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0163_2273 :
    rowColumnCheck integerGrams directData pair0163 2273 = true := by
  apply row_decoded_column integerGrams directData pair0163 pair2273
    2273 pair_query2273.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0163 pair2273
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0163 pair2273
      2 32 64 65 0
      0 0 0 0
      pair_query0163.permutations pair_query2273.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0163 pair2273
        163 2273 32 1 2 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0163 pair_query2273
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 64 65 32
        154 3 0 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0198 ordered_query4387
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 65 64 32
        186 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0199 ordered_query4320
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 64 65 2
        186 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2208 ordered_query4357
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 65 64 2
        154 3 6 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2209 ordered_query4290
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0164_0031 :
    rowColumnCheck integerGrams directData pair0164 31 = true := by
  apply row_decoded_column integerGrams directData pair0164 pair0031
    31 pair_query0031.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair0031
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0164 pair0031
      2 33 0 31 0
      0 0 0 0
      pair_query0164.permutations pair_query0031.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0164 pair0031
        164 31 40 2 8 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0164 pair_query0031
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 31 33
        136 1 10 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0134 ordered_query2110
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0426 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 31 0 33
        160 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0165 ordered_query0033
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 0 31 2
        160 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2211 ordered_query2079
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 31 0 2
        136 1 36 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2242 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1440 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0164_0096 :
    rowColumnCheck integerGrams directData pair0164 96 = true := by
  apply row_decoded_column integerGrams directData pair0164 pair0096
    96 pair_query0096.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair0096
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0164 pair0096
      2 33 1 30 0
      0 0 0 0
      pair_query0164.permutations pair_query0096.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0164 pair0096
        164 96 40 2 8 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0164 pair_query0096
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 30 33
        128 1 20 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0135 ordered_query2043
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0806 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 30 1 33
        168 2 1 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0164 ordered_query0100
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 1 30 2
        168 2 19 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2212 ordered_query2012
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 30 1 2
        128 1 16 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2241 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0670 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0164_0164 :
    rowColumnCheck integerGrams directData pair0164 164 = true := by
  apply row_decoded_column integerGrams directData pair0164 pair0164
    164 pair_query0164.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair0164
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0164 pair0164
      2 33 2 33 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0164.permutations pair_query0164.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0164 pair0164
        164 164 40 2 8 8 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0164 pair_query0164
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 33 33
        0 0 2 33 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query2244
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 33 2 33
        40 2 8 8 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0167 ordered_query0167
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 2 33 2
        40 2 19 19 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query2213 ordered_query2213
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 33 2 2
        0 0 33 2 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2244 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2213 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0164_0227 :
    rowColumnCheck integerGrams directData pair0164 227 = true := by
  apply row_decoded_column integerGrams directData pair0164 pair0227
    227 pair_query0227.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair0227
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0164 pair0227
      2 33 3 32 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0164.permutations pair_query0227.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0164 pair0227
        164 227 40 2 8 9 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0164 pair_query0227
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 32 33
        8 1 20 26 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0137 ordered_query2177
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0826 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 3 33
        32 1 2 3 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query0234
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 3 32 2
        32 1 13 12 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query2214 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0532 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 32 3 2
        8 1 36 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2243 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1470 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0164_0354 :
    rowColumnCheck integerGrams directData pair0164 354 = true := by
  apply row_decoded_column integerGrams directData pair0164 pair0354
    354 pair_query0354.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair0354
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0164 pair0354
      2 33 5 34 0
      0 0 0 0
      pair_query0164.permutations pair_query0354.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0164 pair0354
        164 354 40 2 8 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0164 pair_query0354
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 5 34 33
        132 2 8 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0139 ordered_query2311
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 34 5 33
        172 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0168 ordered_query0368
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 5 34 2
        172 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2216 ordered_query2280
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 34 5 2
        132 2 4 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2245 ordered_query0337
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0131 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0164_0593 :
    rowColumnCheck integerGrams directData pair0164 593 = true := by
  apply row_decoded_column integerGrams directData pair0164 pair0593
    593 pair_query0593.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair0593
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0164 pair0593
      2 33 9 35 0
      0 0 0 0
      pair_query0164.permutations pair_query0593.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0164 pair0593
        164 593 40 2 8 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0164 pair_query0593
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 9 35 33
        196 2 8 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0143 ordered_query2378
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 35 9 33
        236 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0169 ordered_query0636
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 9 35 2
        236 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2220 ordered_query2347
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 35 9 2
        196 2 4 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2246 ordered_query0605
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0131 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0164_0816 :
    rowColumnCheck integerGrams directData pair0164 816 = true := by
  apply row_decoded_column integerGrams directData pair0164 pair0816
    816 pair_query0816.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair0816
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0164 pair0816
      2 33 13 36 0
      0 0 0 0
      pair_query0164.permutations pair_query0816.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0164 pair0816
        164 816 40 2 8 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0164 pair_query0816
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 13 36 33
        192 2 8 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0147 ordered_query2445
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 36 13 33
        232 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0170 ordered_query0904
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 13 36 2
        232 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2224 ordered_query2414
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 36 13 2
        192 2 4 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2247 ordered_query0873
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0131 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0164_0960 :
    rowColumnCheck integerGrams directData pair0164 960 = true := by
  apply row_decoded_column integerGrams directData pair0164 pair0960
    960 pair_query0960.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair0960
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0164 pair0960
      2 33 16 24 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0164.permutations pair_query0960.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0164 pair0960
        164 960 40 2 8 11 14
        1 (-1) 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0164 pair_query0960
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 16 24 33
        138 2 1 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0150 ordered_query1641
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 24 16 33
        162 2 8 20 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0158 ordered_query1105
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 16 24 2
        162 2 25 19 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query2227 ordered_query1610
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 24 16 2
        138 2 27 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2235 ordered_query1074
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0164_1009 :
    rowColumnCheck integerGrams directData pair0164 1009 = true := by
  apply row_decoded_column integerGrams directData pair0164 pair1009
    1009 pair_query1009.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair1009
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0164 pair1009
      2 33 17 23 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0164.permutations pair_query1009.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0164 pair1009
        164 1009 40 2 8 10 14
        1 (-1) (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0164 pair_query1009
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 17 23 33
        130 2 8 20 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0151 ordered_query1574
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 23 17 33
        170 2 1 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0157 ordered_query1172
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 17 23 2
        170 2 27 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2228 ordered_query1543
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 23 17 2
        130 2 25 19 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query2234 ordered_query1141
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_0164_1061 :
    rowColumnCheck integerGrams directData pair0164 1061 = true := by
  apply row_decoded_column integerGrams directData pair0164 pair1061
    1061 pair_query1061.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair1061
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0164 pair1061
      2 33 18 26 0
      0 0 0 0
      pair_query0164.permutations pair_query1061.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0164 pair1061
        164 1061 40 2 8 13 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0164 pair_query1061
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 26 33
        2 1 2 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query1775
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 26 18 33
        42 2 8 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0160 ordered_query1239
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 18 26 2
        42 2 27 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2229 ordered_query1744
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 26 18 2
        2 1 33 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2237 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1332 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0164_1108 :
    rowColumnCheck integerGrams directData pair0164 1108 = true := by
  apply row_decoded_column integerGrams directData pair0164 pair1108
    1108 pair_query1108.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair1108
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0164 pair1108
      2 33 19 25 0
      0 0 0 0
      pair_query0164.permutations pair_query1108.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0164 pair1108
        164 1108 40 2 8 12 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0164 pair_query1108
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 19 25 33
        10 2 8 22 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0153 ordered_query1708
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 19 33
        34 1 2 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query1306
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 19 25 2
        34 1 33 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2230 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1332 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 25 19 2
        10 2 27 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2236 ordered_query1275
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0164_1851 :
    rowColumnCheck integerGrams directData pair0164 1851 = true := by
  apply row_decoded_column integerGrams directData pair0164 pair1851
    1851 pair_query1851.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair1851
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0164 pair1851
      2 33 38 46 0
      0 0 0 0
      pair_query0164.permutations pair_query1851.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0164 pair1851
        164 1851 40 2 8 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0164 pair_query1851
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 38 46 33
        129 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0172 ordered_query3115
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 46 38 33
        169 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0180 ordered_query2579
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 38 46 2
        169 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2249 ordered_query3084
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 46 38 2
        129 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2257 ordered_query2548
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0164_2096 :
    rowColumnCheck integerGrams directData pair0164 2096 = true := by
  apply row_decoded_column integerGrams directData pair0164 pair2096
    2096 pair_query2096.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair2096
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0164 pair2096
      2 33 48 56 0
      0 0 0 0
      pair_query0164.permutations pair_query2096.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0164 pair2096
        164 2096 40 2 8 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0164 pair_query2096
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 48 56 33
        145 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0182 ordered_query3785
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 56 48 33
        185 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0190 ordered_query3249
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 48 56 2
        185 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2259 ordered_query3754
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 56 48 2
        145 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2267 ordered_query3218
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0164_2241 :
    rowColumnCheck integerGrams directData pair0164 2241 = true := by
  apply row_decoded_column integerGrams directData pair0164 pair2241
    2241 pair_query2241.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0164 pair2241
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0164 pair2241
      2 33 58 66 0
      0 0 0 0
      pair_query0164.permutations pair_query2241.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0164 pair2241
        164 2241 40 2 8 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0164 pair_query2241
        holo_map040 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 58 66 33
        144 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0192 ordered_query4455
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 66 58 33
        184 3 0 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0200 ordered_query3919
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 58 66 2
        184 3 4 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2269 ordered_query4424
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 66 58 2
        144 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2277 ordered_query3888
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0165_0165 :
    rowColumnCheck integerGrams directData pair0165 165 = true := by
  apply row_decoded_column integerGrams directData pair0165 pair0165
    165 pair_query0165.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0165 pair0165
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0165 pair0165
      2 34 2 34 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0165.permutations pair_query0165.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0165 pair0165
        165 165 172 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0165 pair_query0165
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 34 34
        0 0 2 34 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query2312
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 34 2 34
        172 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0168 ordered_query0168
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 2 34 2
        172 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2280 ordered_query2280
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 34 2 2
        0 0 34 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2312 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2280 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0165_0290 :
    rowColumnCheck integerGrams directData pair0165 290 = true := by
  apply row_decoded_column integerGrams directData pair0165 pair0290
    290 pair_query0290.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0165 pair0290
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0165 pair0290
      2 34 4 32 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0165.permutations pair_query0290.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0165 pair0290
        165 290 172 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0165 pair_query0290
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 4 32 34
        140 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0138 ordered_query2178
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 4 34
        32 1 2 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query0302
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 4 32 2
        32 1 14 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2282 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 32 4 2
        140 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2310 ordered_query0270
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0165_0353 :
    rowColumnCheck integerGrams directData pair0165 353 = true := by
  apply row_decoded_column integerGrams directData pair0165 pair0353
    353 pair_query0353.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0165 pair0353
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0165 pair0353
      2 34 5 33 0
      0 0 0 0
      pair_query0165.permutations pair_query0353.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0165 pair0353
        165 353 172 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0165 pair_query0353
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 5 33 34
        132 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0139 ordered_query2245
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 33 5 34
        40 2 8 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0167 ordered_query0369
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 5 33 2
        40 2 11 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2283 ordered_query2213
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 33 5 2
        132 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2311 ordered_query0337
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0165_0411 :
    rowColumnCheck integerGrams directData pair0165 411 = true := by
  apply row_decoded_column integerGrams directData pair0165 pair0411
    411 pair_query0411.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0165 pair0411
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0165 pair0411
      2 34 6 30 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0165.permutations pair_query0411.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0165 pair0411
        165 411 172 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0165 pair_query0411
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 30 34
        4 1 2 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query2044
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 30 6 34
        168 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0164 ordered_query0436
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 6 30 2
        168 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2284 ordered_query2012
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 30 6 2
        4 1 16 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2308 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0652 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0165_0472 :
    rowColumnCheck integerGrams directData pair0165 472 = true := by
  apply row_decoded_column integerGrams directData pair0165 pair0472
    472 pair_query0472.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0165 pair0472
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0165 pair0472
      2 34 7 31 0
      0 0 0 0
      pair_query0165.permutations pair_query0472.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0165 pair0472
        165 472 172 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0165 pair_query0472
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 7 31 34
        12 2 8 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0141 ordered_query2111
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 31 7 34
        160 2 8 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0165 ordered_query0503
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 7 31 2
        160 2 11 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2285 ordered_query2079
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 31 7 2
        12 2 13 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2309 ordered_query0471
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0165_0651 :
    rowColumnCheck integerGrams directData pair0165 651 = true := by
  apply row_decoded_column integerGrams directData pair0165 pair0651
    651 pair_query0651.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0165 pair0651
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0165 pair0651
      2 34 10 36 0
      0 0 0 0
      pair_query0165.permutations pair_query0651.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0165 pair0651
        165 651 172 3 0 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0165 pair_query0651
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 36 34
        68 1 2 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query2446
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 36 10 34
        232 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0170 ordered_query0704
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 10 36 2
        232 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2288 ordered_query2414
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 36 10 2
        68 1 26 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2314 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1052 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0165_0868 :
    rowColumnCheck integerGrams directData pair0165 868 = true := by
  apply row_decoded_column integerGrams directData pair0165 pair0868
    868 pair_query0868.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0165 pair0868
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0165 pair0868
      2 34 14 35 0
      0 0 0 0
      pair_query0165.permutations pair_query0868.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0165 pair0868
        165 868 172 3 0 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0165 pair_query0868
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 35 34
        64 1 2 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query2379
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 35 14 34
        236 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0169 ordered_query0972
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 14 35 2
        236 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2292 ordered_query2347
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 35 14 2
        64 1 36 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2313 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1452 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0165_1062 :
    rowColumnCheck integerGrams directData pair0165 1062 = true := by
  apply row_decoded_column integerGrams directData pair0165 pair1062
    1062 pair_query1062.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0165 pair1062
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0165 pair1062
      2 34 18 27 0
      0 0 0 0
      pair_query0165.permutations pair_query1062.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0165 pair1062
        165 1062 172 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0165 pair_query1062
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 27 34
        2 1 2 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query1843
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 27 18 34
        174 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0161 ordered_query1240
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 18 27 2
        174 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2296 ordered_query1811
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 27 18 2
        2 1 34 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2305 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1372 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0165_1155 :
    rowColumnCheck integerGrams directData pair0165 1155 = true := by
  apply row_decoded_column integerGrams directData pair0165 pair1155
    1155 pair_query1155.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0165 pair1155
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0165 pair1155
      2 34 20 25 0
      0 0 0 0
      pair_query0165.permutations pair_query1155.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0165 pair1155
        165 1155 172 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0165 pair_query1155
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 20 25 34
        142 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0154 ordered_query1709
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 20 34
        34 1 2 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query1374
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 20 25 2
        34 1 34 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2298 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1372 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 25 20 2
        142 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2303 ordered_query1342
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0166_0166 :
    rowColumnCheck integerGrams directData pair0166 166 = true := by
  apply row_decoded_column integerGrams directData pair0166 pair0166
    166 pair_query0166.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0166 pair0166
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0166 pair0166
      2 35 2 35 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0166.permutations pair_query0166.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0166 pair0166
        166 166 236 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0166 pair_query0166
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 35 35
        0 0 2 35 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query2380
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 35 2 35
        236 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0169 ordered_query0169
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 2 35 2
        236 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2347 ordered_query2347
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 35 2 2
        0 0 35 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2380 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2347 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0166_0417 :
    rowColumnCheck integerGrams directData pair0166 417 = true := by
  apply row_decoded_column integerGrams directData pair0166 pair0417
    417 pair_query0417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0166 pair0417
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0166 pair0417
      2 35 6 36 0
      0 0 0 0
      pair_query0166.permutations pair_query0417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0166 pair0417
        166 417 236 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0166 pair_query0417
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 36 35
        4 1 2 36 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query2447
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 36 6 35
        232 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0170 ordered_query0437
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 6 36 2
        232 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2351 ordered_query2414
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 36 6 2
        4 1 26 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2381 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1052 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0166_0532 :
    rowColumnCheck integerGrams directData pair0166 532 = true := by
  apply row_decoded_column integerGrams directData pair0166 pair0532
    532 pair_query0532.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0166 pair0532
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0166 pair0532
      2 35 8 32 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0166.permutations pair_query0532.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0166 pair0532
        166 532 236 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0166 pair_query0532
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 8 32 35
        204 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0142 ordered_query2179
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 8 35
        32 1 2 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query0571
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 8 32 2
        32 1 15 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2353 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0612 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 32 8 2
        204 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2377 ordered_query0538
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0166_0591 :
    rowColumnCheck integerGrams directData pair0166 591 = true := by
  apply row_decoded_column integerGrams directData pair0166 pair0591
    591 pair_query0591.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0166 pair0591
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0166 pair0591
      2 35 9 33 0
      0 0 0 0
      pair_query0166.permutations pair_query0591.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0166 pair0591
        166 591 236 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0166 pair_query0591
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 9 33 35
        196 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0143 ordered_query2246
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 33 9 35
        40 2 8 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0167 ordered_query0638
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 9 33 2
        40 2 12 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2354 ordered_query2213
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 33 9 2
        196 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2378 ordered_query0605
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0166_0645 :
    rowColumnCheck integerGrams directData pair0166 645 = true := by
  apply row_decoded_column integerGrams directData pair0166 pair0645
    645 pair_query0645.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0166 pair0645
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0166 pair0645
      2 35 10 30 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0166.permutations pair_query0645.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0166 pair0645
        166 645 236 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0166 pair_query0645
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 30 35
        68 1 2 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query2045
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 30 10 35
        168 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0164 ordered_query0705
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 10 30 2
        168 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2355 ordered_query2012
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 30 10 2
        68 1 16 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2375 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0652 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0166_0702 :
    rowColumnCheck integerGrams directData pair0166 702 = true := by
  apply row_decoded_column integerGrams directData pair0166 pair0702
    702 pair_query0702.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0166 pair0702
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0166 pair0702
      2 35 11 31 0
      0 0 0 0
      pair_query0166.permutations pair_query0702.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0166 pair0702
        166 702 236 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0166 pair_query0702
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 11 31 35
        76 2 8 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0145 ordered_query2112
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 31 11 35
        160 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0165 ordered_query0772
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 11 31 2
        160 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2356 ordered_query2079
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 31 11 2
        76 2 13 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2376 ordered_query0739
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0166_0867 :
    rowColumnCheck integerGrams directData pair0166 867 = true := by
  apply row_decoded_column integerGrams directData pair0166 pair0867
    867 pair_query0867.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0166 pair0867
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0166 pair0867
      2 35 14 34 0
      0 0 0 0
      pair_query0166.permutations pair_query0867.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0166 pair0867
        166 867 236 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0166 pair_query0867
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 34 35
        64 1 2 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query2313
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 34 14 35
        172 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0168 ordered_query0973
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 14 34 2
        172 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2359 ordered_query2280
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 34 14 2
        64 1 26 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2379 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1052 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0166_1063 :
    rowColumnCheck integerGrams directData pair0166 1063 = true := by
  apply row_decoded_column integerGrams directData pair0166 pair1063
    1063 pair_query1063.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0166 pair1063
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0166 pair1063
      2 35 18 28 0
      0 0 0 0
      pair_query0166.permutations pair_query1063.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0166 pair1063
        166 1063 236 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0166 pair_query1063
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 28 35
        2 1 2 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query1911
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 28 18 35
        238 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0162 ordered_query1241
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 18 28 2
        238 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2363 ordered_query1878
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 28 18 2
        2 1 35 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2373 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1412 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0166_1201 :
    rowColumnCheck integerGrams directData pair0166 1201 = true := by
  apply row_decoded_column integerGrams directData pair0166 pair1201
    1201 pair_query1201.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0166 pair1201
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0166 pair1201
      2 35 21 25 0
      0 0 0 0
      pair_query0166.permutations pair_query1201.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0166 pair1201
        166 1201 236 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0166 pair_query1201
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 21 25 35
        206 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0155 ordered_query1710
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 21 35
        34 1 2 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query1442
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 21 25 2
        34 1 35 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2366 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 25 21 2
        206 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2370 ordered_query1409
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0167_0167 :
    rowColumnCheck integerGrams directData pair0167 167 = true := by
  apply row_decoded_column integerGrams directData pair0167 pair0167
    167 pair_query0167.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0167 pair0167
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0167 pair0167
      2 36 2 36 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0167.permutations pair_query0167.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0167 pair0167
        167 167 232 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0167 pair_query0167
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 36 36
        0 0 2 36 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query2448
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 36 2 36
        232 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0170 ordered_query0170
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 2 36 2
        232 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2414 ordered_query2414
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 36 2 2
        0 0 36 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2448 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2414 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0167_0416 :
    rowColumnCheck integerGrams directData pair0167 416 = true := by
  apply row_decoded_column integerGrams directData pair0167 pair0416
    416 pair_query0416.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0167 pair0416
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0167 pair0416
      2 36 6 35 0
      0 0 0 0
      pair_query0167.permutations pair_query0416.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0167 pair0416
        167 416 232 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0167 pair_query0416
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 35 36
        4 1 2 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query2381
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 35 6 36
        236 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0169 ordered_query0438
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 6 35 2
        236 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2418 ordered_query2347
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 35 6 2
        4 1 36 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2447 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1452 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0167_0649 :
    rowColumnCheck integerGrams directData pair0167 649 = true := by
  apply row_decoded_column integerGrams directData pair0167 pair0649
    649 pair_query0649.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0167 pair0649
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0167 pair0649
      2 36 10 34 0
      0 0 0 0
      pair_query0167.permutations pair_query0649.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0167 pair0649
        167 649 232 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0167 pair_query0649
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 34 36
        68 1 2 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query2314
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 34 10 36
        172 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0168 ordered_query0706
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 10 34 2
        172 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2422 ordered_query2280
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 34 10 2
        68 1 36 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2446 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1452 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0167_0758 :
    rowColumnCheck integerGrams directData pair0167 758 = true := by
  apply row_decoded_column integerGrams directData pair0167 pair0758
    758 pair_query0758.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0167 pair0758
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0167 pair0758
      2 36 12 32 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0167.permutations pair_query0758.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0167 pair0758
        167 758 232 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0167 pair_query0758
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 12 32 36
        200 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0146 ordered_query2180
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 12 36
        32 1 2 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query0840
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 12 32 2
        32 1 16 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2424 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0652 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 32 12 2
        200 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2444 ordered_query0806
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0167_0813 :
    rowColumnCheck integerGrams directData pair0167 813 = true := by
  apply row_decoded_column integerGrams directData pair0167 pair0813
    813 pair_query0813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0167 pair0813
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0167 pair0813
      2 36 13 33 0
      0 0 0 0
      pair_query0167.permutations pair_query0813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0167 pair0813
        167 813 232 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0167 pair_query0813
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 13 33 36
        192 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0147 ordered_query2247
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 33 13 36
        40 2 8 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0167 ordered_query0907
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 13 33 2
        40 2 13 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2425 ordered_query2213
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 33 13 2
        192 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2445 ordered_query0873
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0167_0863 :
    rowColumnCheck integerGrams directData pair0167 863 = true := by
  apply row_decoded_column integerGrams directData pair0167 pair0863
    863 pair_query0863.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0167 pair0863
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0167 pair0863
      2 36 14 30 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0167.permutations pair_query0863.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0167 pair0863
        167 863 232 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0167 pair_query0863
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 30 36
        64 1 2 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query2046
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 30 14 36
        168 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0164 ordered_query0974
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 14 30 2
        168 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2426 ordered_query2012
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 30 14 2
        64 1 16 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2442 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0652 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0167_0916 :
    rowColumnCheck integerGrams directData pair0167 916 = true := by
  apply row_decoded_column integerGrams directData pair0167 pair0916
    916 pair_query0916.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0167 pair0916
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0167 pair0916
      2 36 15 31 0
      0 0 0 0
      pair_query0167.permutations pair_query0916.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0167 pair0916
        167 916 232 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0167 pair_query0916
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 15 31 36
        72 2 8 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0149 ordered_query2113
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 31 15 36
        160 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0165 ordered_query1041
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 15 31 2
        160 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2427 ordered_query2079
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 31 15 2
        72 2 13 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2443 ordered_query1007
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0167_1064 :
    rowColumnCheck integerGrams directData pair0167 1064 = true := by
  apply row_decoded_column integerGrams directData pair0167 pair1064
    1064 pair_query1064.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0167 pair1064
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0167 pair1064
      2 36 18 29 0
      0 0 0 0
      pair_query0167.permutations pair_query1064.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0167 pair1064
        167 1064 232 3 0 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0167 pair_query1064
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 29 36
        2 1 2 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query1979
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 29 18 36
        234 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0163 ordered_query1242
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 18 29 2
        234 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2430 ordered_query1945
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 29 18 2
        2 1 36 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2441 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1452 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0167_1246 :
    rowColumnCheck integerGrams directData pair0167 1246 = true := by
  apply row_decoded_column integerGrams directData pair0167 pair1246
    1246 pair_query1246.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0167 pair1246
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0167 pair1246
      2 36 22 25 0
      0 0 0 0
      pair_query0167.permutations pair_query1246.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0167 pair1246
        167 1246 232 3 0 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0167 pair_query1246
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 22 25 36
        202 3 0 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0156 ordered_query1711
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 22 36
        34 1 2 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query1510
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 22 25 2
        34 1 36 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2434 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1452 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 25 22 2
        202 3 17 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2437 ordered_query1476
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0168_0039 :
    rowColumnCheck integerGrams directData pair0168 39 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair0039
    39 pair_query0039.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair0039
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair0039
      2 37 0 39 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query0168.permutations pair_query0039.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair0039
        168 39 137 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query0039
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 39 37
        136 1 10 17 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query0134 ordered_query2650
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 0 37
        1 1 2 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query0173 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 39 2
        1 1 10 12 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query2479 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 39 0 2
        136 1 7 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query2518 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0280 (by decide +kernel))
  · exact scalar030_05

theorem coefficient_0168_0106 :
    rowColumnCheck integerGrams directData pair0168 106 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair0106
    106 pair_query0106.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair0106
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair0106
      2 37 1 40 0
      0 0 0 0
      pair_query0168.permutations pair_query0106.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair0106
        168 106 137 2 1 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query0106
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 40 37
        128 1 20 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0135 ordered_query2717
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0817 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 40 1 37
        9 2 8 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0174 ordered_query0104
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 1 40 2
        9 2 10 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2480 ordered_query2682
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 40 1 2
        128 1 7 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2519 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0310 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0168_0168 :
    rowColumnCheck integerGrams directData pair0168 168 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair0168
    168 pair_query0168.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair0168
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair0168
      2 37 2 37 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query0168.permutations pair_query0168.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair0168
        168 168 137 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query0168
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 37 37
        0 0 2 37 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0136 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 2 37
        137 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0171 ordered_query0171
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 2 37 2
        137 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query2481 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 2 2
        0 0 37 2 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query2516 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2481 (by decide +kernel))
  · exact scalar030_07

theorem coefficient_0168_0233 :
    rowColumnCheck integerGrams directData pair0168 233 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair0233
    233 pair_query0233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair0233
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair0233
      2 37 3 38 0
      0 0 0 0
      pair_query0168.permutations pair_query0233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair0233
        168 233 137 2 1 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query0233
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 38 37
        8 1 20 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0137 ordered_query2583
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0817 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 38 3 37
        129 2 8 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0172 ordered_query0238
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 3 38 2
        129 2 10 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2482 ordered_query2548
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 38 3 2
        8 1 7 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2517 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0310 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0168_0422 :
    rowColumnCheck integerGrams directData pair0168 422 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair0422
    422 pair_query0422.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair0422
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair0422
      2 37 6 41 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0168.permutations pair_query0422.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair0422
        168 422 137 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query0422
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 41 37
        4 1 2 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query2784
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 41 6 37
        141 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0175 ordered_query0439
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 6 41 2
        141 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2485 ordered_query2749
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 41 6 2
        4 1 7 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2520 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0292 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0168_0657 :
    rowColumnCheck integerGrams directData pair0168 657 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair0657
    657 pair_query0657.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair0657
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair0657
      2 37 10 42 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0168.permutations pair_query0657.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair0657
        168 657 137 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query0657
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 42 37
        68 1 2 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query2851
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 42 10 37
        205 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0176 ordered_query0707
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 10 42 2
        205 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2489 ordered_query2816
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 42 10 2
        68 1 7 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2521 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0292 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0168_0876 :
    rowColumnCheck integerGrams directData pair0168 876 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair0876
    876 pair_query0876.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair0876
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair0876
      2 37 14 43 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0168.permutations pair_query0876.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair0876
        168 876 137 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query0876
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 43 37
        64 1 2 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query2918
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 43 14 37
        201 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0177 ordered_query0975
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 14 43 2
        201 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2493 ordered_query2883
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 43 14 2
        64 1 7 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2522 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0292 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0168_1079 :
    rowColumnCheck integerGrams directData pair0168 1079 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair1079
    1079 pair_query1079.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair1079
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair1079
      2 37 18 44 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0168.permutations pair_query1079.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair1079
        168 1079 137 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query1079
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 44 37
        2 1 2 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query2985
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 44 18 37
        139 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0178 ordered_query1243
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 18 44 2
        139 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2497 ordered_query2950
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 44 18 2
        2 1 7 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2523 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0292 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0168_1395 :
    rowColumnCheck integerGrams directData pair0168 1395 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair1395
    1395 pair_query1395.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair1395
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair1395
      2 37 25 45 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0168.permutations pair_query1395.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair1395
        168 1395 137 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query1395
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 45 37
        34 1 2 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query3052
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 45 25 37
        171 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0179 ordered_query1712
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 25 45 2
        171 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2504 ordered_query3017
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 45 25 2
        34 1 7 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2524 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0292 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0168_1662 :
    rowColumnCheck integerGrams directData pair0168 1662 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair1662
    1662 pair_query1662.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair1662
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair1662
      2 37 32 46 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0168.permutations pair_query1662.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair1662
        168 1662 137 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query1662
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 46 37
        32 1 2 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query3119
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 46 32 37
        169 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0180 ordered_query2181
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 32 46 2
        169 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2511 ordered_query3084
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 46 32 2
        32 1 7 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2525 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0292 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0168_2080 :
    rowColumnCheck integerGrams directData pair0168 2080 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair2080
    2080 pair_query2080.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair2080
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair2080
      2 37 47 59 0
      0 0 0 0
      pair_query0168.permutations pair_query2080.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair2080
        168 2080 137 2 1 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query2080
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 59 37
        153 2 1 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0181 ordered_query3990
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 47 37
        16 1 2 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 59 2
        16 1 30 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2526 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1212 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 59 47 2
        153 2 20 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2538 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0168_2100 :
    rowColumnCheck integerGrams directData pair0168 2100 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair2100
    2100 pair_query2100.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair2100
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair2100
      2 37 48 60 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0168.permutations pair_query2100.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair2100
        168 2100 137 2 1 12 14
        1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query2100
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 48 60 37
        145 2 8 25 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0182 ordered_query4057
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 60 48 37
        24 2 8 21 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0194 ordered_query3253
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 48 60 2
        24 2 24 19 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2527 ordered_query4022
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 60 48 2
        145 2 20 19 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2539 ordered_query3218
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_00

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0168_2115 :
    rowColumnCheck integerGrams directData pair0168 2115 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair2115
    2115 pair_query2115.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair2115
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair2115
      2 37 49 57 0
      0 0 0 0
      pair_query0168.permutations pair_query2115.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair2115
        168 2115 137 2 1 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query2115
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 57 37
        17 1 2 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 49 37
        152 2 1 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0191 ordered_query3320
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 49 57 2
        152 2 24 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2528 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 49 2
        17 1 20 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2536 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0812 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0168_2133 :
    rowColumnCheck integerGrams directData pair0168 2133 = true := by
  apply row_decoded_column integerGrams directData pair0168 pair2133
    2133 pair_query2133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0168 pair2133
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0168 pair2133
      2 37 50 58 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0168.permutations pair_query2133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0168 pair2133
        168 2133 137 2 1 13 14
        1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0168 pair_query2133
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 50 58 37
        25 2 8 25 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0184 ordered_query3923
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 58 50 37
        144 2 8 21 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0192 ordered_query3387
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 50 58 2
        144 2 24 19 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2529 ordered_query3888
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 58 50 2
        25 2 20 19 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2537 ordered_query3352
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0169_0040 :
    rowColumnCheck integerGrams directData pair0169 40 = true := by
  apply row_decoded_column integerGrams directData pair0169 pair0040
    40 pair_query0040.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair0040
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0169 pair0040
      2 38 0 40 0
      0 0 0 0
      pair_query0169.permutations pair_query0040.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0169 pair0040
        169 40 129 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0169 pair_query0040
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 40 38
        136 1 10 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0134 ordered_query2718
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0437 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 40 0 38
        9 2 8 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0174 ordered_query0038
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 0 40 2
        9 2 17 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2546 ordered_query2682
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 40 0 2
        136 1 27 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2586 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1080 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0169_0105 :
    rowColumnCheck integerGrams directData pair0169 105 = true := by
  apply row_decoded_column integerGrams directData pair0169 pair0105
    105 pair_query0105.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair0105
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0169 pair0105
      2 38 1 39 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0169.permutations pair_query0105.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0169 pair0105
        169 105 129 2 8 9 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0169 pair_query0105
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 39 38
        128 1 20 27 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0135 ordered_query2651
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0827 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 1 38
        1 1 2 1 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query0105
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 1 39 2
        1 1 11 12 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query2547 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0452 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 39 1 2
        128 1 37 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2585 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1510 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0169_0169 :
    rowColumnCheck integerGrams directData pair0169 169 = true := by
  apply row_decoded_column integerGrams directData pair0169 pair0169
    169 pair_query0169.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair0169
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0169 pair0169
      2 38 2 38 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0169.permutations pair_query0169.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0169 pair0169
        169 169 129 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0169 pair_query0169
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 38 38
        0 0 2 38 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query2584
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 38 2 38
        129 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0172 ordered_query0172
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 2 38 2
        129 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query2548 ordered_query2548
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 38 2 2
        0 0 38 2 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2584 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2548 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0169_0232 :
    rowColumnCheck integerGrams directData pair0169 232 = true := by
  apply row_decoded_column integerGrams directData pair0169 pair0232
    232 pair_query0232.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair0232
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0169 pair0232
      2 38 3 37 0
      0 0 0 0
      pair_query0169.permutations pair_query0232.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0169 pair0232
        169 232 129 2 8 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0169 pair_query0232
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 37 38
        8 1 20 7 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0137 ordered_query2517
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0807 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 3 38
        137 2 1 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0171 ordered_query0239
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 3 37 2
        137 2 18 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2549 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 37 3 2
        8 1 17 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2583 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0710 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0169_0482 :
    rowColumnCheck integerGrams directData pair0169 482 = true := by
  apply row_decoded_column integerGrams directData pair0169 pair0482
    482 pair_query0482.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair0482
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0169 pair0482
      2 38 7 41 0
      0 0 0 0
      pair_query0169.permutations pair_query0482.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0169 pair0482
        169 482 129 2 8 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0169 pair_query0482
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 7 41 38
        12 2 8 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0141 ordered_query2785
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 41 7 38
        141 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0175 ordered_query0507
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 7 41 2
        141 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2553 ordered_query2749
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 41 7 2
        12 2 5 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2587 ordered_query0471
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0169_0713 :
    rowColumnCheck integerGrams directData pair0169 713 = true := by
  apply row_decoded_column integerGrams directData pair0169 pair0713
    713 pair_query0713.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair0713
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0169 pair0713
      2 38 11 42 0
      0 0 0 0
      pair_query0169.permutations pair_query0713.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0169 pair0713
        169 713 129 2 8 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0169 pair_query0713
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 11 42 38
        76 2 8 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0145 ordered_query2852
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 42 11 38
        205 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0176 ordered_query0775
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 11 42 2
        205 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2557 ordered_query2816
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 42 11 2
        76 2 5 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2588 ordered_query0739
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0169_0928 :
    rowColumnCheck integerGrams directData pair0169 928 = true := by
  apply row_decoded_column integerGrams directData pair0169 pair0928
    928 pair_query0928.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair0928
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0169 pair0928
      2 38 15 43 0
      0 0 0 0
      pair_query0169.permutations pair_query0928.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0169 pair0928
        169 928 129 2 8 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0169 pair_query0928
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 15 43 38
        72 2 8 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0149 ordered_query2919
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 43 15 38
        201 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0177 ordered_query1043
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 15 43 2
        201 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2561 ordered_query2883
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 43 15 2
        72 2 5 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2589 ordered_query1007
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0169_1127 :
    rowColumnCheck integerGrams directData pair0169 1127 = true := by
  apply row_decoded_column integerGrams directData pair0169 pair1127
    1127 pair_query1127.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair1127
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0169 pair1127
      2 38 19 44 0
      0 0 0 0
      pair_query0169.permutations pair_query1127.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0169 pair1127
        169 1127 129 2 8 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0169 pair_query1127
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 19 44 38
        10 2 8 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0153 ordered_query2986
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 44 19 38
        139 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0178 ordered_query1311
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 19 44 2
        139 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2565 ordered_query2950
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 44 19 2
        10 2 5 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2590 ordered_query1275
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0169_1436 :
    rowColumnCheck integerGrams directData pair0169 1436 = true := by
  apply row_decoded_column integerGrams directData pair0169 pair1436
    1436 pair_query1436.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair1436
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0169 pair1436
      2 38 26 45 0
      0 0 0 0
      pair_query0169.permutations pair_query1436.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0169 pair1436
        169 1436 129 2 8 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0169 pair_query1436
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 26 45 38
        42 2 8 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0160 ordered_query3053
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 45 26 38
        171 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0179 ordered_query1780
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 26 45 2
        171 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2572 ordered_query3017
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 45 26 2
        42 2 5 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2591 ordered_query1744
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0169_1696 :
    rowColumnCheck integerGrams directData pair0169 1696 = true := by
  apply row_decoded_column integerGrams directData pair0169 pair1696
    1696 pair_query1696.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair1696
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0169 pair1696
      2 38 33 46 0
      0 0 0 0
      pair_query0169.permutations pair_query1696.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0169 pair1696
        169 1696 129 2 8 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0169 pair_query1696
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 33 46 38
        40 2 8 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0167 ordered_query3120
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 46 33 38
        169 3 0 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0180 ordered_query2249
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 33 46 2
        169 3 9 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2579 ordered_query3084
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 46 33 2
        40 2 5 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2592 ordered_query2213
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0169_2081 :
    rowColumnCheck integerGrams directData pair0169 2081 = true := by
  apply row_decoded_column integerGrams directData pair0169 pair2081
    2081 pair_query2081.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair2081
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0169 pair2081
      2 38 47 60 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0169.permutations pair_query2081.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0169 pair2081
        169 2081 129 2 8 10 14
        (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0169 pair_query2081
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 60 38
        153 2 1 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0181 ordered_query4058
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 60 47 38
        24 2 8 20 28
        1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0194 ordered_query3187
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 47 60 2
        24 2 25 19 28
        (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query2593 ordered_query4022
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 60 47 2
        153 2 22 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2606 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0169_2099 :
    rowColumnCheck integerGrams directData pair0169 2099 = true := by
  apply row_decoded_column integerGrams directData pair0169 pair2099
    2099 pair_query2099.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair2099
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0169 pair2099
      2 38 48 59 0
      0 0 0 0
      pair_query0169.permutations pair_query2099.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0169 pair2099
        169 2099 129 2 8 13 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0169 pair_query2099
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 48 59 38
        145 2 8 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0182 ordered_query3991
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 48 38
        16 1 2 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query3254
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 48 59 2
        16 1 31 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2594 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 59 48 2
        145 2 23 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2605 ordered_query3218
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0169_2116 :
    rowColumnCheck integerGrams directData pair0169 2116 = true := by
  apply row_decoded_column integerGrams directData pair0169 pair2116
    2116 pair_query2116.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair2116
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0169 pair2116
      2 38 49 58 0
      0 0 0 0
      pair_query0169.permutations pair_query2116.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0169 pair2116
        169 2116 129 2 8 12 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0169 pair_query2116
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 58 38
        17 1 2 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query3924
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 58 49 38
        144 2 8 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0192 ordered_query3321
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 49 58 2
        144 2 27 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2595 ordered_query3888
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 58 49 2
        17 1 21 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2604 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0852 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0169_2132 :
    rowColumnCheck integerGrams directData pair0169 2132 = true := by
  apply row_decoded_column integerGrams directData pair0169 pair2132
    2132 pair_query2132.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0169 pair2132
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0169 pair2132
      2 38 50 57 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query0169.permutations pair_query2132.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0169 pair2132
        169 2132 129 2 8 11 14
        (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0169 pair_query2132
        holo_map129 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 50 57 38
        25 2 8 24 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0184 ordered_query3857
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 50 38
        152 2 1 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0191 ordered_query3388
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 50 57 2
        152 2 26 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2596 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 57 50 2
        25 2 21 19 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query2603 ordered_query3352
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
  · exact scalar030_01

theorem coefficient_0170_0037 :
    rowColumnCheck integerGrams directData pair0170 37 = true := by
  apply row_decoded_column integerGrams directData pair0170 pair0037
    37 pair_query0037.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair0037
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0170 pair0037
      2 39 0 37 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0170.permutations pair_query0037.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0170 pair0037
        170 37 1 1 2 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0170 pair_query0037
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 37 39
        136 1 10 7 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0134 ordered_query2518
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 0 39
        137 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0171 ordered_query0039
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 0 37 2
        137 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query2613 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 37 0 2
        136 1 17 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query2650 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0680 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0170_0104 :
    rowColumnCheck integerGrams directData pair0170 104 = true := by
  apply row_decoded_column integerGrams directData pair0170 pair0104
    104 pair_query0104.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair0104
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0170 pair0104
      2 39 1 38 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0170.permutations pair_query0104.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0170 pair0104
        170 104 1 1 2 1 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0170 pair_query0104
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 38 39
        128 1 20 37 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0135 ordered_query2585
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0837 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 38 1 39
        129 2 8 9 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0172 ordered_query0106
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 1 38 2
        129 2 18 19 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query2614 ordered_query2548
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 38 1 2
        128 1 27 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2651 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1110 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0170_0170 :
    rowColumnCheck integerGrams directData pair0170 170 = true := by
  apply row_decoded_column integerGrams directData pair0170 pair0170
    170 pair_query0170.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair0170
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0170 pair0170
      2 39 2 39 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0170.permutations pair_query0170.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0170 pair0170
        170 170 1 1 2 2 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0170 pair_query0170
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 39 39
        0 0 2 39 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 2 39
        1 1 2 2 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query0173
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 2 39 2
        1 1 12 12 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query2615 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 2 2
        0 0 39 2 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query2652 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2615 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0170_0235 :
    rowColumnCheck integerGrams directData pair0170 235 = true := by
  apply row_decoded_column integerGrams directData pair0170 pair0235
    235 pair_query0235.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair0235
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0170 pair0235
      2 39 3 40 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0170.permutations pair_query0235.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0170 pair0235
        170 235 1 1 2 3 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0170 pair_query0235
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 40 39
        8 1 20 37 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0137 ordered_query2719
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0837 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 40 3 39
        9 2 8 9 28
        1 1 (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0174 ordered_query0240
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 3 40 2
        9 2 18 19 28
        1 1 (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query2616 ordered_query2682
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 40 3 2
        8 1 27 30 40
        1 1 (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2653 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1110 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0170_0299 :
    rowColumnCheck integerGrams directData pair0170 299 = true := by
  apply row_decoded_column integerGrams directData pair0170 pair0299
    299 pair_query0299.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair0299
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0170 pair0299
      2 39 4 41 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0170.permutations pair_query0299.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0170 pair0299
        170 299 1 1 2 4 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0170 pair_query0299
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 4 41 39
        140 2 1 14 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0138 ordered_query2786
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 41 4 39
        141 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0175 ordered_query0307
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 4 41 2
        141 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2617 ordered_query2749
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 41 4 2
        140 2 5 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2654 ordered_query0270
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0150 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0170_0542 :
    rowColumnCheck integerGrams directData pair0170 542 = true := by
  apply row_decoded_column integerGrams directData pair0170 pair0542
    542 pair_query0542.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair0542
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0170 pair0542
      2 39 8 42 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0170.permutations pair_query0542.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0170 pair0542
        170 542 1 1 2 5 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0170 pair_query0542
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 8 42 39
        204 2 1 14 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0142 ordered_query2853
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 42 8 39
        205 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0176 ordered_query0575
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 8 42 2
        205 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2621 ordered_query2816
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 42 8 2
        204 2 5 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2655 ordered_query0538
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0150 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0170_0769 :
    rowColumnCheck integerGrams directData pair0170 769 = true := by
  apply row_decoded_column integerGrams directData pair0170 pair0769
    769 pair_query0769.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair0769
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0170 pair0769
      2 39 12 43 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0170.permutations pair_query0769.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0170 pair0769
        170 769 1 1 2 6 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0170 pair_query0769
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 12 43 39
        200 2 1 14 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0146 ordered_query2920
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 43 12 39
        201 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0177 ordered_query0843
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 12 43 2
        201 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2625 ordered_query2883
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 43 12 2
        200 2 5 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2656 ordered_query0806
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0150 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0170_0980 :
    rowColumnCheck integerGrams directData pair0170 980 = true := by
  apply row_decoded_column integerGrams directData pair0170 pair0980
    980 pair_query0980.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair0980
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0170 pair0980
      2 39 16 44 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0170.permutations pair_query0980.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0170 pair0980
        170 980 1 1 2 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0170 pair_query0980
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 16 44 39
        138 2 1 14 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0150 ordered_query2987
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 44 16 39
        139 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0178 ordered_query1111
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 16 44 2
        139 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2629 ordered_query2950
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 44 16 2
        138 2 5 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2657 ordered_query1074
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0150 (by decide +kernel))
  · exact scalar057_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0170_1310 :
    rowColumnCheck integerGrams directData pair0170 1310 = true := by
  apply row_decoded_column integerGrams directData pair0170 pair1310
    1310 pair_query1310.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair1310
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0170 pair1310
      2 39 23 45 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0170.permutations pair_query1310.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0170 pair1310
        170 1310 1 1 2 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0170 pair_query1310
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 23 45 39
        170 2 1 14 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0157 ordered_query3054
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 45 23 39
        171 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0179 ordered_query1580
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 23 45 2
        171 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2636 ordered_query3017
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 45 23 2
        170 2 5 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2658 ordered_query1543
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0150 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0170_1591 :
    rowColumnCheck integerGrams directData pair0170 1591 = true := by
  apply row_decoded_column integerGrams directData pair0170 pair1591
    1591 pair_query1591.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair1591
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0170 pair1591
      2 39 30 46 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0170.permutations pair_query1591.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0170 pair1591
        170 1591 1 1 2 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0170 pair_query1591
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 30 46 39
        168 2 1 14 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0164 ordered_query3121
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 46 30 39
        169 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0180 ordered_query2049
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 30 46 2
        169 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2643 ordered_query3084
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 46 30 2
        168 2 5 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2659 ordered_query2012
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0150 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0170_2078 :
    rowColumnCheck integerGrams directData pair0170 2078 = true := by
  apply row_decoded_column integerGrams directData pair0170 pair2078
    2078 pair_query2078.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair2078
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0170 pair2078
      2 39 47 57 0
      0 0 0 0
      pair_query0170.permutations pair_query2078.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0170 pair2078
        170 2078 1 1 2 10 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0170 pair_query2078
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 57 39
        153 2 1 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0181 ordered_query3858
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 47 39
        152 2 1 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0191 ordered_query3188
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 47 57 2
        152 2 25 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2660 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 57 47 2
        153 2 21 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2670 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0170_2098 :
    rowColumnCheck integerGrams directData pair0170 2098 = true := by
  apply row_decoded_column integerGrams directData pair0170 pair2098
    2098 pair_query2098.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair2098
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0170 pair2098
      2 39 48 58 0
      0 0 0 0
      pair_query0170.permutations pair_query2098.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0170 pair2098
        170 2098 1 1 2 11 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0170 pair_query2098
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 48 58 39
        145 2 8 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0182 ordered_query3925
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 58 48 39
        144 2 8 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0192 ordered_query3255
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 48 58 2
        144 2 26 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2661 ordered_query3888
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 58 48 2
        145 2 22 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2671 ordered_query3218
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0170_2117 :
    rowColumnCheck integerGrams directData pair0170 2117 = true := by
  apply row_decoded_column integerGrams directData pair0170 pair2117
    2117 pair_query2117.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair2117
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0170 pair2117
      2 39 49 59 0
      0 0 0 0
      pair_query0170.permutations pair_query2117.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0170 pair2117
        170 2117 1 1 2 12 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0170 pair_query2117
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 59 39
        17 1 2 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query3992
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 49 39
        16 1 2 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query3322
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 49 59 2
        16 1 32 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2662 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 59 49 2
        17 1 22 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2672 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0892 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0170_2135 :
    rowColumnCheck integerGrams directData pair0170 2135 = true := by
  apply row_decoded_column integerGrams directData pair0170 pair2135
    2135 pair_query2135.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair2135
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0170 pair2135
      2 39 50 60 0
      0 0 0 0
      pair_query0170.permutations pair_query2135.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0170 pair2135
        170 2135 1 1 2 13 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0170 pair_query2135
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 50 60 39
        25 2 8 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0184 ordered_query4059
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 60 50 39
        24 2 8 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0194 ordered_query3389
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 50 60 2
        24 2 26 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2663 ordered_query4022
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 60 50 2
        25 2 22 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2673 ordered_query3352
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0170_2152 :
    rowColumnCheck integerGrams directData pair0170 2152 = true := by
  apply row_decoded_column integerGrams directData pair0170 pair2152
    2152 pair_query2152.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair2152
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0170 pair2152
      2 39 51 61 0
      0 0 0 0
      pair_query0170.permutations pair_query2152.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0170 pair2152
        170 2152 1 1 2 14 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0170 pair_query2152
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 51 61 39
        157 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0185 ordered_query4126
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 61 51 39
        156 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0195 ordered_query3456
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 51 61 2
        156 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2664 ordered_query4089
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 61 51 2
        157 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2674 ordered_query3419
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0170_2168 :
    rowColumnCheck integerGrams directData pair0170 2168 = true := by
  apply row_decoded_column integerGrams directData pair0170 pair2168
    2168 pair_query2168.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair2168
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0170 pair2168
      2 39 52 62 0
      0 0 0 0
      pair_query0170.permutations pair_query2168.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0170 pair2168
        170 2168 1 1 2 15 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0170 pair_query2168
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 52 62 39
        221 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0186 ordered_query4193
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 62 52 39
        220 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0196 ordered_query3523
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 52 62 2
        220 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2665 ordered_query4156
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 62 52 2
        221 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2675 ordered_query3486
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0170_2183 :
    rowColumnCheck integerGrams directData pair0170 2183 = true := by
  apply row_decoded_column integerGrams directData pair0170 pair2183
    2183 pair_query2183.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair2183
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0170 pair2183
      2 39 53 63 0
      0 0 0 0
      pair_query0170.permutations pair_query2183.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0170 pair2183
        170 2183 1 1 2 16 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0170 pair_query2183
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 53 63 39
        217 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0187 ordered_query4260
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 63 53 39
        216 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0197 ordered_query3590
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 53 63 2
        216 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2666 ordered_query4223
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 63 53 2
        217 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2676 ordered_query3553
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0170_2197 :
    rowColumnCheck integerGrams directData pair0170 2197 = true := by
  apply row_decoded_column integerGrams directData pair0170 pair2197
    2197 pair_query2197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair2197
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0170 pair2197
      2 39 54 64 0
      0 0 0 0
      pair_query0170.permutations pair_query2197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0170 pair2197
        170 2197 1 1 2 17 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0170 pair_query2197
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 54 64 39
        155 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0188 ordered_query4327
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 64 54 39
        154 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0198 ordered_query3657
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 54 64 2
        154 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2667 ordered_query4290
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 64 54 2
        155 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2677 ordered_query3620
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0170_2210 :
    rowColumnCheck integerGrams directData pair0170 2210 = true := by
  apply row_decoded_column integerGrams directData pair0170 pair2210
    2210 pair_query2210.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair2210
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0170 pair2210
      2 39 55 65 0
      0 0 0 0
      pair_query0170.permutations pair_query2210.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0170 pair2210
        170 2210 1 1 2 18 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0170 pair_query2210
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 55 65 39
        187 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0189 ordered_query4394
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 65 55 39
        186 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0199 ordered_query3724
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 55 65 2
        186 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2668 ordered_query4357
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 65 55 2
        187 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2678 ordered_query3687
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0170_2222 :
    rowColumnCheck integerGrams directData pair0170 2222 = true := by
  apply row_decoded_column integerGrams directData pair0170 pair2222
    2222 pair_query2222.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0170 pair2222
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0170 pair2222
      2 39 56 66 0
      0 0 0 0
      pair_query0170.permutations pair_query2222.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0170 pair2222
        170 2222 1 1 2 19 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0170 pair_query2222
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 56 66 39
        185 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0190 ordered_query4461
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 66 56 39
        184 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0200 ordered_query3791
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 56 66 2
        184 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2669 ordered_query4424
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 66 56 2
        185 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2679 ordered_query3754
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0171_0038 :
    rowColumnCheck integerGrams directData pair0171 38 = true := by
  apply row_decoded_column integerGrams directData pair0171 pair0038
    38 pair_query0038.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair0038
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0171 pair0038
      2 40 0 38 0
      0 0 0 0
      pair_query0171.permutations pair_query0038.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0171 pair0038
        171 38 9 2 8 0 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0171 pair_query0038
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 38 40
        136 1 10 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0134 ordered_query2586
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 38 0 40
        129 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0172 ordered_query0040
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 0 38 2
        129 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2680 ordered_query2548
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 38 0 2
        136 1 37 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2718 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1480 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0171_0103 :
    rowColumnCheck integerGrams directData pair0171 103 = true := by
  apply row_decoded_column integerGrams directData pair0171 pair0103
    103 pair_query0103.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair0103
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0171 pair0103
      2 40 1 37 0
      0 0 0 0
      pair_query0171.permutations pair_query0103.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0171 pair0103
        171 103 9 2 8 1 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0171 pair_query0103
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 37 40
        128 1 20 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0135 ordered_query2519
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0807 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 1 40
        137 2 1 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0171 ordered_query0107
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 1 37 2
        137 2 19 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2681 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 37 1 2
        128 1 17 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2717 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0710 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0171_0171 :
    rowColumnCheck integerGrams directData pair0171 171 = true := by
  apply row_decoded_column integerGrams directData pair0171 pair0171
    171 pair_query0171.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair0171
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0171 pair0171
      2 40 2 40 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0171.permutations pair_query0171.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0171 pair0171
        171 171 9 2 8 8 14
        1 1 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0171 pair_query0171
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 40 40
        0 0 2 40 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query2720
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 40 2 40
        9 2 8 8 28
        1 1 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0174 ordered_query0174
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 2 40 2
        9 2 19 19 28
        1 1 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query2682 ordered_query2682
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 40 2 2
        0 0 40 2 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2720 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2682 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0171_0234 :
    rowColumnCheck integerGrams directData pair0171 234 = true := by
  apply row_decoded_column integerGrams directData pair0171 pair0234
    234 pair_query0234.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair0234
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0171 pair0234
      2 40 3 39 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0171.permutations pair_query0234.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0171 pair0234
        171 234 9 2 8 9 14
        1 1 (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0171 pair_query0234
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 39 40
        8 1 20 27 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0137 ordered_query2653
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0827 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 3 40
        1 1 2 3 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query0241
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 3 39 2
        1 1 13 12 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query2683 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0532 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 39 3 2
        8 1 37 30 40
        1 1 (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2719 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1510 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0171_0361 :
    rowColumnCheck integerGrams directData pair0171 361 = true := by
  apply row_decoded_column integerGrams directData pair0171 pair0361
    361 pair_query0361.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair0361
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0171 pair0361
      2 40 5 41 0
      0 0 0 0
      pair_query0171.permutations pair_query0361.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0171 pair0361
        171 361 9 2 8 2 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0171 pair_query0361
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 5 41 40
        132 2 8 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0139 ordered_query2787
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 41 5 40
        141 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0175 ordered_query0375
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 5 41 2
        141 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2685 ordered_query2749
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 41 5 2
        132 2 5 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2721 ordered_query0337
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0171_0600 :
    rowColumnCheck integerGrams directData pair0171 600 = true := by
  apply row_decoded_column integerGrams directData pair0171 pair0600
    600 pair_query0600.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair0600
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0171 pair0600
      2 40 9 42 0
      0 0 0 0
      pair_query0171.permutations pair_query0600.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0171 pair0600
        171 600 9 2 8 3 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0171 pair_query0600
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 9 42 40
        196 2 8 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0143 ordered_query2854
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 42 9 40
        205 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0176 ordered_query0643
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 9 42 2
        205 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2689 ordered_query2816
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 42 9 2
        196 2 5 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2722 ordered_query0605
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0171_0823 :
    rowColumnCheck integerGrams directData pair0171 823 = true := by
  apply row_decoded_column integerGrams directData pair0171 pair0823
    823 pair_query0823.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair0823
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0171 pair0823
      2 40 13 43 0
      0 0 0 0
      pair_query0171.permutations pair_query0823.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0171 pair0823
        171 823 9 2 8 4 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0171 pair_query0823
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 13 43 40
        192 2 8 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0147 ordered_query2921
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 43 13 40
        201 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0177 ordered_query0911
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 13 43 2
        201 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2693 ordered_query2883
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 43 13 2
        192 2 5 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2723 ordered_query0873
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0171_1030 :
    rowColumnCheck integerGrams directData pair0171 1030 = true := by
  apply row_decoded_column integerGrams directData pair0171 pair1030
    1030 pair_query1030.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair1030
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0171 pair1030
      2 40 17 44 0
      0 0 0 0
      pair_query0171.permutations pair_query1030.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0171 pair1030
        171 1030 9 2 8 5 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0171 pair_query1030
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 17 44 40
        130 2 8 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0151 ordered_query2988
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 44 17 40
        139 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0178 ordered_query1179
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 17 44 2
        139 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2697 ordered_query2950
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 44 17 2
        130 2 5 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2724 ordered_query1141
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0171_1353 :
    rowColumnCheck integerGrams directData pair0171 1353 = true := by
  apply row_decoded_column integerGrams directData pair0171 pair1353
    1353 pair_query1353.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair1353
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0171 pair1353
      2 40 24 45 0
      0 0 0 0
      pair_query0171.permutations pair_query1353.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0171 pair1353
        171 1353 9 2 8 6 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0171 pair_query1353
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 24 45 40
        162 2 8 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0158 ordered_query3055
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 45 24 40
        171 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0179 ordered_query1648
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 24 45 2
        171 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2704 ordered_query3017
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 45 24 2
        162 2 5 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2725 ordered_query1610
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0171_1627 :
    rowColumnCheck integerGrams directData pair0171 1627 = true := by
  apply row_decoded_column integerGrams directData pair0171 pair1627
    1627 pair_query1627.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair1627
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0171 pair1627
      2 40 31 46 0
      0 0 0 0
      pair_query0171.permutations pair_query1627.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0171 pair1627
        171 1627 9 2 8 7 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0171 pair_query1627
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 31 46 40
        160 2 8 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0165 ordered_query3122
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 46 31 40
        169 3 0 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0180 ordered_query2117
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 31 46 2
        169 3 10 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2711 ordered_query3084
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 46 31 2
        160 2 5 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2726 ordered_query2079
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0171_2079 :
    rowColumnCheck integerGrams directData pair0171 2079 = true := by
  apply row_decoded_column integerGrams directData pair0171 pair2079
    2079 pair_query2079.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair2079
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0171 pair2079
      2 40 47 58 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0171.permutations pair_query2079.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0171 pair2079
        171 2079 9 2 8 10 14
        1 1 (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0171 pair_query2079
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 58 40
        153 2 1 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0181 ordered_query3926
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 58 47 40
        144 2 8 20 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0192 ordered_query3189
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 47 58 2
        144 2 25 19 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query2727 ordered_query3888
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 58 47 2
        153 2 23 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2738 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0171_2097 :
    rowColumnCheck integerGrams directData pair0171 2097 = true := by
  apply row_decoded_column integerGrams directData pair0171 pair2097
    2097 pair_query2097.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair2097
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0171 pair2097
      2 40 48 57 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0171.permutations pair_query2097.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0171 pair2097
        171 2097 9 2 8 11 14
        1 1 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0171 pair_query2097
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 48 57 40
        145 2 8 24 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0182 ordered_query3859
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 48 40
        152 2 1 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0191 ordered_query3256
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 48 57 2
        152 2 27 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2728 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 57 48 2
        145 2 21 19 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query2737 ordered_query3218
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
  · exact scalar030_00

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0171_2118 :
    rowColumnCheck integerGrams directData pair0171 2118 = true := by
  apply row_decoded_column integerGrams directData pair0171 pair2118
    2118 pair_query2118.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair2118
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0171 pair2118
      2 40 49 60 0
      0 0 0 0
      pair_query0171.permutations pair_query2118.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0171 pair2118
        171 2118 9 2 8 12 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0171 pair_query2118
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 60 40
        17 1 2 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query4060
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 60 49 40
        24 2 8 22 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0194 ordered_query3323
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 49 60 2
        24 2 27 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2729 ordered_query4022
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 60 49 2
        17 1 23 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2740 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0932 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0171_2134 :
    rowColumnCheck integerGrams directData pair0171 2134 = true := by
  apply row_decoded_column integerGrams directData pair0171 pair2134
    2134 pair_query2134.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0171 pair2134
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0171 pair2134
      2 40 50 59 0
      0 0 0 0
      pair_query0171.permutations pair_query2134.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0171 pair2134
        171 2134 9 2 8 13 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0171 pair_query2134
        holo_map009 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 50 59 40
        25 2 8 26 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0184 ordered_query3993
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 50 40
        16 1 2 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query3390
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 50 59 2
        16 1 33 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2730 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1332 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 59 50 2
        25 2 23 19 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2739 ordered_query3352
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0172_0172 :
    rowColumnCheck integerGrams directData pair0172 172 = true := by
  apply row_decoded_column integerGrams directData pair0172 pair0172
    172 pair_query0172.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0172 pair0172
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0172 pair0172
      2 41 2 41 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0172.permutations pair_query0172.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0172 pair0172
        172 172 141 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0172 pair_query0172
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 41 41
        0 0 2 41 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query2788
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 41 2 41
        141 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0175 ordered_query0175
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 2 41 2
        141 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2749 ordered_query2749
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 41 2 2
        0 0 41 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2788 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2749 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0172_0297 :
    rowColumnCheck integerGrams directData pair0172 297 = true := by
  apply row_decoded_column integerGrams directData pair0172 pair0297
    297 pair_query0297.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0172 pair0297
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0172 pair0297
      2 41 4 39 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0172.permutations pair_query0297.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0172 pair0297
        172 297 141 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0172 pair_query0297
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 4 39 41
        140 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0138 ordered_query2654
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 4 41
        1 1 2 4 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query0309
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 4 39 2
        1 1 14 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2751 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 39 4 2
        140 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2786 ordered_query0270
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0172_0360 :
    rowColumnCheck integerGrams directData pair0172 360 = true := by
  apply row_decoded_column integerGrams directData pair0172 pair0360
    360 pair_query0360.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0172 pair0360
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0172 pair0360
      2 41 5 40 0
      0 0 0 0
      pair_query0172.permutations pair_query0360.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0172 pair0360
        172 360 141 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0172 pair_query0360
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 5 40 41
        132 2 8 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0139 ordered_query2721
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 40 5 41
        9 2 8 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0174 ordered_query0376
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 5 40 2
        9 2 11 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2752 ordered_query2682
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 40 5 2
        132 2 14 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2787 ordered_query0337
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0172_0418 :
    rowColumnCheck integerGrams directData pair0172 418 = true := by
  apply row_decoded_column integerGrams directData pair0172 pair0418
    418 pair_query0418.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0172 pair0418
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0172 pair0418
      2 41 6 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0172.permutations pair_query0418.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0172 pair0418
        172 418 141 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0172 pair_query0418
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 37 41
        4 1 2 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query2520
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 6 41
        137 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0171 ordered_query0443
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 6 37 2
        137 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2753 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 37 6 2
        4 1 17 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2784 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0692 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0172_0479 :
    rowColumnCheck integerGrams directData pair0172 479 = true := by
  apply row_decoded_column integerGrams directData pair0172 pair0479
    479 pair_query0479.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0172 pair0479
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0172 pair0479
      2 41 7 38 0
      0 0 0 0
      pair_query0172.permutations pair_query0479.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0172 pair0479
        172 479 141 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0172 pair_query0479
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 7 38 41
        12 2 8 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0141 ordered_query2587
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 38 7 41
        129 2 8 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0172 ordered_query0510
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 7 38 2
        129 2 11 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2754 ordered_query2548
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 38 7 2
        12 2 14 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2785 ordered_query0471
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0172_0658 :
    rowColumnCheck integerGrams directData pair0172 658 = true := by
  apply row_decoded_column integerGrams directData pair0172 pair0658
    658 pair_query0658.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0172 pair0658
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0172 pair0658
      2 41 10 43 0
      0 0 0 0
      pair_query0172.permutations pair_query0658.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0172 pair0658
        172 658 141 3 0 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0172 pair_query0658
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 43 41
        68 1 2 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query2922
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 43 10 41
        201 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0177 ordered_query0711
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 10 43 2
        201 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2757 ordered_query2883
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 43 10 2
        68 1 27 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2790 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1092 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0172_0875 :
    rowColumnCheck integerGrams directData pair0172 875 = true := by
  apply row_decoded_column integerGrams directData pair0172 pair0875
    875 pair_query0875.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0172 pair0875
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0172 pair0875
      2 41 14 42 0
      0 0 0 0
      pair_query0172.permutations pair_query0875.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0172 pair0875
        172 875 141 3 0 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0172 pair_query0875
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 42 41
        64 1 2 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query2855
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 42 14 41
        205 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0176 ordered_query0979
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 14 42 2
        205 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2761 ordered_query2816
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 42 14 2
        64 1 37 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2789 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1492 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0172_2119 :
    rowColumnCheck integerGrams directData pair0172 2119 = true := by
  apply row_decoded_column integerGrams directData pair0172 pair2119
    2119 pair_query2119.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0172 pair2119
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0172 pair2119
      2 41 49 61 0
      0 0 0 0
      pair_query0172.permutations pair_query2119.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0172 pair2119
        172 2119 141 3 0 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0172 pair_query2119
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 61 41
        17 1 2 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query4128
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 61 49 41
        156 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0195 ordered_query3324
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 49 61 2
        156 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2796 ordered_query4089
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 61 49 2
        17 1 24 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2808 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0972 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0172_2150 :
    rowColumnCheck integerGrams directData pair0172 2150 = true := by
  apply row_decoded_column integerGrams directData pair0172 pair2150
    2150 pair_query2150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0172 pair2150
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0172 pair2150
      2 41 51 59 0
      0 0 0 0
      pair_query0172.permutations pair_query2150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0172 pair2150
        172 2150 141 3 0 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0172 pair_query2150
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 51 59 41
        157 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0185 ordered_query3994
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 51 41
        16 1 2 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query3458
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 51 59 2
        16 1 34 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2798 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1372 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 59 51 2
        157 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2806 ordered_query3419
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0173_0173 :
    rowColumnCheck integerGrams directData pair0173 173 = true := by
  apply row_decoded_column integerGrams directData pair0173 pair0173
    173 pair_query0173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0173 pair0173
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0173 pair0173
      2 42 2 42 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0173.permutations pair_query0173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0173 pair0173
        173 173 205 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0173 pair_query0173
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 42 42
        0 0 2 42 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query2856
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 42 2 42
        205 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0176 ordered_query0176
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 2 42 2
        205 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2816 ordered_query2816
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 42 2 2
        0 0 42 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2856 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2816 (by decide +kernel))
  · exact scalar030_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0173_0424 :
    rowColumnCheck integerGrams directData pair0173 424 = true := by
  apply row_decoded_column integerGrams directData pair0173 pair0424
    424 pair_query0424.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0173 pair0424
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0173 pair0424
      2 42 6 43 0
      0 0 0 0
      pair_query0173.permutations pair_query0424.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0173 pair0424
        173 424 205 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0173 pair_query0424
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 43 42
        4 1 2 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query2923
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 43 6 42
        201 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0177 ordered_query0444
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 6 43 2
        201 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2820 ordered_query2883
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 43 6 2
        4 1 27 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2857 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1092 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0173_0539 :
    rowColumnCheck integerGrams directData pair0173 539 = true := by
  apply row_decoded_column integerGrams directData pair0173 pair0539
    539 pair_query0539.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0173 pair0539
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0173 pair0539
      2 42 8 39 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0173.permutations pair_query0539.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0173 pair0539
        173 539 205 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0173 pair_query0539
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 8 39 42
        204 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0142 ordered_query2655
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 8 42
        1 1 2 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query0578
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 8 39 2
        1 1 15 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2822 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0612 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 39 8 2
        204 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2853 ordered_query0538
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0173_0598 :
    rowColumnCheck integerGrams directData pair0173 598 = true := by
  apply row_decoded_column integerGrams directData pair0173 pair0598
    598 pair_query0598.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0173 pair0598
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0173 pair0598
      2 42 9 40 0
      0 0 0 0
      pair_query0173.permutations pair_query0598.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0173 pair0598
        173 598 205 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0173 pair_query0598
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 9 40 42
        196 2 8 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0143 ordered_query2722
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 40 9 42
        9 2 8 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0174 ordered_query0645
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 9 40 2
        9 2 12 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2823 ordered_query2682
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 40 9 2
        196 2 14 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2854 ordered_query0605
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0173_0652 :
    rowColumnCheck integerGrams directData pair0173 652 = true := by
  apply row_decoded_column integerGrams directData pair0173 pair0652
    652 pair_query0652.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0173 pair0652
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0173 pair0652
      2 42 10 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0173.permutations pair_query0652.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0173 pair0652
        173 652 205 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0173 pair_query0652
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 37 42
        68 1 2 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query2521
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 10 42
        137 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0171 ordered_query0712
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 10 37 2
        137 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2824 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 37 10 2
        68 1 17 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2851 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0692 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0173_0709 :
    rowColumnCheck integerGrams directData pair0173 709 = true := by
  apply row_decoded_column integerGrams directData pair0173 pair0709
    709 pair_query0709.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0173 pair0709
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0173 pair0709
      2 42 11 38 0
      0 0 0 0
      pair_query0173.permutations pair_query0709.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0173 pair0709
        173 709 205 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0173 pair_query0709
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 11 38 42
        76 2 8 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0145 ordered_query2588
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 38 11 42
        129 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0172 ordered_query0779
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 11 38 2
        129 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2825 ordered_query2548
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 38 11 2
        76 2 14 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2852 ordered_query0739
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0173_0874 :
    rowColumnCheck integerGrams directData pair0173 874 = true := by
  apply row_decoded_column integerGrams directData pair0173 pair0874
    874 pair_query0874.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0173 pair0874
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0173 pair0874
      2 42 14 41 0
      0 0 0 0
      pair_query0173.permutations pair_query0874.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0173 pair0874
        173 874 205 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0173 pair_query0874
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 41 42
        64 1 2 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query2789
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 41 14 42
        141 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0175 ordered_query0980
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 14 41 2
        141 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2828 ordered_query2749
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 41 14 2
        64 1 27 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2855 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1092 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0173_2120 :
    rowColumnCheck integerGrams directData pair0173 2120 = true := by
  apply row_decoded_column integerGrams directData pair0173 pair2120
    2120 pair_query2120.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0173 pair2120
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0173 pair2120
      2 42 49 62 0
      0 0 0 0
      pair_query0173.permutations pair_query2120.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0173 pair2120
        173 2120 205 3 0 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0173 pair_query2120
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 62 42
        17 1 2 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query4196
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 62 49 42
        220 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0196 ordered_query3325
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 49 62 2
        220 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2863 ordered_query4156
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 62 49 2
        17 1 25 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2876 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1012 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0173_2165 :
    rowColumnCheck integerGrams directData pair0173 2165 = true := by
  apply row_decoded_column integerGrams directData pair0173 pair2165
    2165 pair_query2165.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0173 pair2165
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0173 pair2165
      2 42 52 59 0
      0 0 0 0
      pair_query0173.permutations pair_query2165.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0173 pair2165
        173 2165 205 3 0 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0173 pair_query2165
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 52 59 42
        221 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0186 ordered_query3995
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 52 42
        16 1 2 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query3526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 52 59 2
        16 1 35 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2866 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 59 52 2
        221 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2873 ordered_query3486
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0174_0174 :
    rowColumnCheck integerGrams directData pair0174 174 = true := by
  apply row_decoded_column integerGrams directData pair0174 pair0174
    174 pair_query0174.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0174 pair0174
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0174 pair0174
      2 43 2 43 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0174.permutations pair_query0174.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0174 pair0174
        174 174 201 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0174 pair_query0174
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 43 43
        0 0 2 43 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query2924
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 43 2 43
        201 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0177 ordered_query0177
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 2 43 2
        201 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2883 ordered_query2883
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 43 2 2
        0 0 43 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2924 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2883 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0174_0423 :
    rowColumnCheck integerGrams directData pair0174 423 = true := by
  apply row_decoded_column integerGrams directData pair0174 pair0423
    423 pair_query0423.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0174 pair0423
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0174 pair0423
      2 43 6 42 0
      0 0 0 0
      pair_query0174.permutations pair_query0423.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0174 pair0423
        174 423 201 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0174 pair_query0423
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 42 43
        4 1 2 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query2857
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 42 6 43
        205 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0176 ordered_query0445
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 6 42 2
        205 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2887 ordered_query2816
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 42 6 2
        4 1 37 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2923 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1492 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0174_0656 :
    rowColumnCheck integerGrams directData pair0174 656 = true := by
  apply row_decoded_column integerGrams directData pair0174 pair0656
    656 pair_query0656.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0174 pair0656
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0174 pair0656
      2 43 10 41 0
      0 0 0 0
      pair_query0174.permutations pair_query0656.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0174 pair0656
        174 656 201 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0174 pair_query0656
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 41 43
        68 1 2 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query2790
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 41 10 43
        141 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0175 ordered_query0713
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 10 41 2
        141 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2891 ordered_query2749
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 41 10 2
        68 1 37 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2922 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1492 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0174_0765 :
    rowColumnCheck integerGrams directData pair0174 765 = true := by
  apply row_decoded_column integerGrams directData pair0174 pair0765
    765 pair_query0765.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0174 pair0765
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0174 pair0765
      2 43 12 39 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0174.permutations pair_query0765.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0174 pair0765
        174 765 201 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0174 pair_query0765
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 12 39 43
        200 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0146 ordered_query2656
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 12 43
        1 1 2 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query0847
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 12 39 2
        1 1 16 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2893 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0652 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 39 12 2
        200 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2920 ordered_query0806
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
  · exact scalar030_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0174_0820 :
    rowColumnCheck integerGrams directData pair0174 820 = true := by
  apply row_decoded_column integerGrams directData pair0174 pair0820
    820 pair_query0820.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0174 pair0820
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0174 pair0820
      2 43 13 40 0
      0 0 0 0
      pair_query0174.permutations pair_query0820.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0174 pair0820
        174 820 201 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0174 pair_query0820
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 13 40 43
        192 2 8 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0147 ordered_query2723
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 40 13 43
        9 2 8 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0174 ordered_query0914
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 13 40 2
        9 2 13 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2894 ordered_query2682
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 40 13 2
        192 2 14 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2921 ordered_query0873
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0174_0870 :
    rowColumnCheck integerGrams directData pair0174 870 = true := by
  apply row_decoded_column integerGrams directData pair0174 pair0870
    870 pair_query0870.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0174 pair0870
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0174 pair0870
      2 43 14 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0174.permutations pair_query0870.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0174 pair0870
        174 870 201 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0174 pair_query0870
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 37 43
        64 1 2 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query2522
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 14 43
        137 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0171 ordered_query0981
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 14 37 2
        137 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2895 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 37 14 2
        64 1 17 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2918 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0692 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0174_0923 :
    rowColumnCheck integerGrams directData pair0174 923 = true := by
  apply row_decoded_column integerGrams directData pair0174 pair0923
    923 pair_query0923.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0174 pair0923
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0174 pair0923
      2 43 15 38 0
      0 0 0 0
      pair_query0174.permutations pair_query0923.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0174 pair0923
        174 923 201 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0174 pair_query0923
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 15 38 43
        72 2 8 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0149 ordered_query2589
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 38 15 43
        129 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0172 ordered_query1048
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 15 38 2
        129 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2896 ordered_query2548
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 38 15 2
        72 2 14 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2919 ordered_query1007
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0174_2121 :
    rowColumnCheck integerGrams directData pair0174 2121 = true := by
  apply row_decoded_column integerGrams directData pair0174 pair2121
    2121 pair_query2121.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0174 pair2121
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0174 pair2121
      2 43 49 63 0
      0 0 0 0
      pair_query0174.permutations pair_query2121.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0174 pair2121
        174 2121 201 3 0 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0174 pair_query2121
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 63 43
        17 1 2 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query4264
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 63 49 43
        216 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0197 ordered_query3326
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 49 63 2
        216 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2930 ordered_query4223
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 63 49 2
        17 1 26 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2944 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1052 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0174_2179 :
    rowColumnCheck integerGrams directData pair0174 2179 = true := by
  apply row_decoded_column integerGrams directData pair0174 pair2179
    2179 pair_query2179.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0174 pair2179
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0174 pair2179
      2 43 53 59 0
      0 0 0 0
      pair_query0174.permutations pair_query2179.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0174 pair2179
        174 2179 201 3 0 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0174 pair_query2179
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 53 59 43
        217 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0187 ordered_query3996
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 53 43
        16 1 2 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query3594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 53 59 2
        16 1 36 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2934 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1452 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 59 53 2
        217 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2940 ordered_query3553
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0175_0175 :
    rowColumnCheck integerGrams directData pair0175 175 = true := by
  apply row_decoded_column integerGrams directData pair0175 pair0175
    175 pair_query0175.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0175 pair0175
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0175 pair0175
      2 44 2 44 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0175.permutations pair_query0175.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0175 pair0175
        175 175 139 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0175 pair_query0175
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 44 44
        0 0 2 44 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query2992
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 44 2 44
        139 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0178 ordered_query0178
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 2 44 2
        139 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2950 ordered_query2950
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 44 2 2
        0 0 44 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2992 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2950 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0175_0975 :
    rowColumnCheck integerGrams directData pair0175 975 = true := by
  apply row_decoded_column integerGrams directData pair0175 pair0975
    975 pair_query0975.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0175 pair0975
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0175 pair0975
      2 44 16 39 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0175.permutations pair_query0975.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0175 pair0975
        175 975 139 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0175 pair_query0975
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 16 39 44
        138 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0150 ordered_query2657
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 16 44
        1 1 2 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query1116
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 16 39 2
        1 1 17 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2964 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0692 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 39 16 2
        138 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2987 ordered_query1074
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0175_1026 :
    rowColumnCheck integerGrams directData pair0175 1026 = true := by
  apply row_decoded_column integerGrams directData pair0175 pair1026
    1026 pair_query1026.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0175 pair1026
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0175 pair1026
      2 44 17 40 0
      0 0 0 0
      pair_query0175.permutations pair_query1026.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0175 pair1026
        175 1026 139 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0175 pair_query1026
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 17 40 44
        130 2 8 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0151 ordered_query2724
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 40 17 44
        9 2 8 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0174 ordered_query1183
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 17 40 2
        9 2 14 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2965 ordered_query2682
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 40 17 2
        130 2 14 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2988 ordered_query1141
        mixed_map130 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0175_1072 :
    rowColumnCheck integerGrams directData pair0175 1072 = true := by
  apply row_decoded_column integerGrams directData pair0175 pair1072
    1072 pair_query1072.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0175 pair1072
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0175 pair1072
      2 44 18 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0175.permutations pair_query1072.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0175 pair1072
        175 1072 139 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0175 pair_query1072
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 37 44
        2 1 2 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query2523
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 18 44
        137 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0171 ordered_query1250
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 18 37 2
        137 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2966 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 37 18 2
        2 1 17 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2985 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0692 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0175_1121 :
    rowColumnCheck integerGrams directData pair0175 1121 = true := by
  apply row_decoded_column integerGrams directData pair0175 pair1121
    1121 pair_query1121.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0175 pair1121
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0175 pair1121
      2 44 19 38 0
      0 0 0 0
      pair_query0175.permutations pair_query1121.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0175 pair1121
        175 1121 139 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0175 pair_query1121
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 19 38 44
        10 2 8 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0153 ordered_query2590
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 38 19 44
        129 2 8 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0172 ordered_query1317
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 19 38 2
        129 2 14 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2967 ordered_query2548
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 38 19 2
        10 2 14 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2986 ordered_query1275
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0175_1396 :
    rowColumnCheck integerGrams directData pair0175 1396 = true := by
  apply row_decoded_column integerGrams directData pair0175 pair1396
    1396 pair_query1396.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0175 pair1396
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0175 pair1396
      2 44 25 46 0
      0 0 0 0
      pair_query0175.permutations pair_query1396.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0175 pair1396
        175 1396 139 3 0 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0175 pair_query1396
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 46 44
        34 1 2 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query3126
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 46 25 44
        169 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0180 ordered_query1719
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 25 46 2
        169 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2973 ordered_query3084
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 46 25 2
        34 1 27 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2994 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1092 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0175_1661 :
    rowColumnCheck integerGrams directData pair0175 1661 = true := by
  apply row_decoded_column integerGrams directData pair0175 pair1661
    1661 pair_query1661.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0175 pair1661
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0175 pair1661
      2 44 32 45 0
      0 0 0 0
      pair_query0175.permutations pair_query1661.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0175 pair1661
        175 1661 139 3 0 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0175 pair_query1661
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 45 44
        32 1 2 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query3059
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 45 32 44
        171 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0179 ordered_query2188
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 32 45 2
        171 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2980 ordered_query3017
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 45 32 2
        32 1 37 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2993 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1492 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0175_2122 :
    rowColumnCheck integerGrams directData pair0175 2122 = true := by
  apply row_decoded_column integerGrams directData pair0175 pair2122
    2122 pair_query2122.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0175 pair2122
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0175 pair2122
      2 44 49 64 0
      0 0 0 0
      pair_query0175.permutations pair_query2122.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0175 pair2122
        175 2122 139 3 0 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0175 pair_query2122
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 64 44
        17 1 2 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query4332
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 64 49 44
        154 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0198 ordered_query3327
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 49 64 2
        154 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2997 ordered_query4290
        First066Data.first066_mixed_map154 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 64 49 2
        17 1 27 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3012 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1092 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0175_2192 :
    rowColumnCheck integerGrams directData pair0175 2192 = true := by
  apply row_decoded_column integerGrams directData pair0175 pair2192
    2192 pair_query2192.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0175 pair2192
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0175 pair2192
      2 44 54 59 0
      0 0 0 0
      pair_query0175.permutations pair_query2192.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0175 pair2192
        175 2192 139 3 0 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0175 pair_query2192
        holo_map139 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 54 59 44
        155 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0188 ordered_query3997
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 54 44
        16 1 2 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query3662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 54 59 2
        16 1 37 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3002 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 59 54 2
        155 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3007 ordered_query3620
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0176_0176 :
    rowColumnCheck integerGrams directData pair0176 176 = true := by
  apply row_decoded_column integerGrams directData pair0176 pair0176
    176 pair_query0176.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0176 pair0176
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0176 pair0176
      2 45 2 45 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0176.permutations pair_query0176.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0176 pair0176
        176 176 171 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0176 pair_query0176
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 45 45
        0 0 2 45 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 45 2 45
        171 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0179 ordered_query0179
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 2 45 2
        171 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3017 ordered_query3017
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 2 2
        0 0 45 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3060 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3017 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0176_1081 :
    rowColumnCheck integerGrams directData pair0176 1081 = true := by
  apply row_decoded_column integerGrams directData pair0176 pair1081
    1081 pair_query1081.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0176 pair1081
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0176 pair1081
      2 45 18 46 0
      0 0 0 0
      pair_query0176.permutations pair_query1081.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0176 pair1081
        176 1081 171 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0176 pair_query1081
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 46 45
        2 1 2 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query3127
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 46 18 45
        169 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0180 ordered_query1251
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 18 46 2
        169 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3033 ordered_query3084
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 46 18 2
        2 1 27 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3061 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1092 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0176_1304 :
    rowColumnCheck integerGrams directData pair0176 1304 = true := by
  apply row_decoded_column integerGrams directData pair0176 pair1304
    1304 pair_query1304.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0176 pair1304
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0176 pair1304
      2 45 23 39 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0176.permutations pair_query1304.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0176 pair1304
        176 1304 171 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0176 pair_query1304
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 23 39 45
        170 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0157 ordered_query2658
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 23 45
        1 1 2 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 39 2
        1 1 18 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3038 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0732 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 39 23 2
        170 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3054 ordered_query1543
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0176_1348 :
    rowColumnCheck integerGrams directData pair0176 1348 = true := by
  apply row_decoded_column integerGrams directData pair0176 pair1348
    1348 pair_query1348.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0176 pair1348
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0176 pair1348
      2 45 24 40 0
      0 0 0 0
      pair_query0176.permutations pair_query1348.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0176 pair1348
        176 1348 171 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0176 pair_query1348
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 24 40 45
        162 2 8 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0158 ordered_query2725
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 40 24 45
        9 2 8 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0174 ordered_query1653
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 24 40 2
        9 2 15 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3039 ordered_query2682
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 40 24 2
        162 2 14 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3055 ordered_query1610
        mixed_map162 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0176_1387 :
    rowColumnCheck integerGrams directData pair0176 1387 = true := by
  apply row_decoded_column integerGrams directData pair0176 pair1387
    1387 pair_query1387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0176 pair1387
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0176 pair1387
      2 45 25 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0176.permutations pair_query1387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0176 pair1387
        176 1387 171 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0176 pair_query1387
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 37 45
        34 1 2 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query2524
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 25 45
        137 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0171 ordered_query1720
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 25 37 2
        137 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3040 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 37 25 2
        34 1 17 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3052 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0692 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0176_1429 :
    rowColumnCheck integerGrams directData pair0176 1429 = true := by
  apply row_decoded_column integerGrams directData pair0176 pair1429
    1429 pair_query1429.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0176 pair1429
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0176 pair1429
      2 45 26 38 0
      0 0 0 0
      pair_query0176.permutations pair_query1429.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0176 pair1429
        176 1429 171 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0176 pair_query1429
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 26 38 45
        42 2 8 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0160 ordered_query2591
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 38 26 45
        129 2 8 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0172 ordered_query1787
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 26 38 2
        129 2 15 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3041 ordered_query2548
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 38 26 2
        42 2 14 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3053 ordered_query1744
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0176_1660 :
    rowColumnCheck integerGrams directData pair0176 1660 = true := by
  apply row_decoded_column integerGrams directData pair0176 pair1660
    1660 pair_query1660.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0176 pair1660
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0176 pair1660
      2 45 32 44 0
      0 0 0 0
      pair_query0176.permutations pair_query1660.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0176 pair1660
        176 1660 171 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0176 pair_query1660
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 44 45
        32 1 2 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query2993
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 44 32 45
        139 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0178 ordered_query2189
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 32 44 2
        139 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3047 ordered_query2950
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 44 32 2
        32 1 27 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3059 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1092 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0176_2123 :
    rowColumnCheck integerGrams directData pair0176 2123 = true := by
  apply row_decoded_column integerGrams directData pair0176 pair2123
    2123 pair_query2123.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0176 pair2123
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0176 pair2123
      2 45 49 65 0
      0 0 0 0
      pair_query0176.permutations pair_query2123.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0176 pair2123
        176 2123 171 3 0 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0176 pair_query2123
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 65 45
        17 1 2 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 65 49 45
        186 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0199 ordered_query3328
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 49 65 2
        186 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3064 ordered_query4357
        First066Data.first066_mixed_map186 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 49 2
        17 1 28 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1132 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0176_2204 :
    rowColumnCheck integerGrams directData pair0176 2204 = true := by
  apply row_decoded_column integerGrams directData pair0176 pair2204
    2204 pair_query2204.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0176 pair2204
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0176 pair2204
      2 45 55 59 0
      0 0 0 0
      pair_query0176.permutations pair_query2204.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0176 pair2204
        176 2204 171 3 0 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0176 pair_query2204
        holo_map171 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 55 59 45
        187 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0189 ordered_query3998
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 55 45
        16 1 2 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 59 2
        16 1 38 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1532 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 59 55 2
        187 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3074 ordered_query3687
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0177_0177 :
    rowColumnCheck integerGrams directData pair0177 177 = true := by
  apply row_decoded_column integerGrams directData pair0177 pair0177
    177 pair_query0177.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0177 pair0177
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0177 pair0177
      2 46 2 46 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0177.permutations pair_query0177.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0177 pair0177
        177 177 169 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0177 pair_query0177
        holo_map169 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 46 46
        0 0 2 46 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0136 ordered_query3128
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 46 2 46
        169 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0180 ordered_query0180
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 2 46 2
        169 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3084 ordered_query3084
        First066Data.first066_mixed_map169 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 46 2 2
        0 0 46 2 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3128 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3084 (by decide +kernel))
  · exact scalar030_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0177_1080 :
    rowColumnCheck integerGrams directData pair0177 1080 = true := by
  apply row_decoded_column integerGrams directData pair0177 pair1080
    1080 pair_query1080.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0177 pair1080
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0177 pair1080
      2 46 18 45 0
      0 0 0 0
      pair_query0177.permutations pair_query1080.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0177 pair1080
        177 1080 169 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0177 pair_query1080
        holo_map169 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 45 46
        2 1 2 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query3061
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 45 18 46
        171 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0179 ordered_query1252
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 18 45 2
        171 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3100 ordered_query3017
        mixed_map171 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 45 18 2
        2 1 37 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3127 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1492 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0177_1394 :
    rowColumnCheck integerGrams directData pair0177 1394 = true := by
  apply row_decoded_column integerGrams directData pair0177 pair1394
    1394 pair_query1394.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0177 pair1394
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0177 pair1394
      2 46 25 44 0
      0 0 0 0
      pair_query0177.permutations pair_query1394.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0177 pair1394
        177 1394 169 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0177 pair_query1394
        holo_map169 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 44 46
        34 1 2 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query2994
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 44 25 46
        139 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0178 ordered_query1721
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 25 44 2
        139 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3107 ordered_query2950
        mixed_map139 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 44 25 2
        34 1 37 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3126 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1492 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0177_1584 :
    rowColumnCheck integerGrams directData pair0177 1584 = true := by
  apply row_decoded_column integerGrams directData pair0177 pair1584
    1584 pair_query1584.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0177 pair1584
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0177 pair1584
      2 46 30 39 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0177.permutations pair_query1584.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0177 pair1584
        177 1584 169 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0177 pair_query1584
        holo_map169 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 30 39 46
        168 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0164 ordered_query2659
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 30 46
        1 1 2 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query2056
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 30 39 2
        1 1 19 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3112 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0772 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 39 30 2
        168 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3121 ordered_query2012
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0177_1621 :
    rowColumnCheck integerGrams directData pair0177 1621 = true := by
  apply row_decoded_column integerGrams directData pair0177 pair1621
    1621 pair_query1621.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0177 pair1621
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0177 pair1621
      2 46 31 40 0
      0 0 0 0
      pair_query0177.permutations pair_query1621.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0177 pair1621
        177 1621 169 3 0 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0177 pair_query1621
        holo_map169 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 31 40 46
        160 2 8 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0165 ordered_query2726
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 40 31 46
        9 2 8 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0174 ordered_query2123
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 31 40 2
        9 2 16 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3113 ordered_query2682
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 40 31 2
        160 2 14 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3122 ordered_query2079
        First066Data.first066_mixed_map160 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0177_1653 :
    rowColumnCheck integerGrams directData pair0177 1653 = true := by
  apply row_decoded_column integerGrams directData pair0177 pair1653
    1653 pair_query1653.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0177 pair1653
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0177 pair1653
      2 46 32 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0177.permutations pair_query1653.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0177 pair1653
        177 1653 169 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0177 pair_query1653
        holo_map169 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 37 46
        32 1 2 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query2525
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 32 46
        137 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0171 ordered_query2190
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 32 37 2
        137 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3114 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 37 32 2
        32 1 17 12 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3119 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0692 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0177_1688 :
    rowColumnCheck integerGrams directData pair0177 1688 = true := by
  apply row_decoded_column integerGrams directData pair0177 pair1688
    1688 pair_query1688.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0177 pair1688
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0177 pair1688
      2 46 33 38 0
      0 0 0 0
      pair_query0177.permutations pair_query1688.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0177 pair1688
        177 1688 169 3 0 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0177 pair_query1688
        holo_map169 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 33 38 46
        40 2 8 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0167 ordered_query2592
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 38 33 46
        129 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0172 ordered_query2257
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 33 38 2
        129 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3115 ordered_query2548
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 38 33 2
        40 2 14 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3120 ordered_query2213
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0177_2124 :
    rowColumnCheck integerGrams directData pair0177 2124 = true := by
  apply row_decoded_column integerGrams directData pair0177 pair2124
    2124 pair_query2124.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0177 pair2124
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0177 pair2124
      2 46 49 66 0
      0 0 0 0
      pair_query0177.permutations pair_query2124.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0177 pair2124
        177 2124 169 3 0 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0177 pair_query2124
        holo_map169 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 66 46
        17 1 2 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query4468
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 66 49 46
        184 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0200 ordered_query3329
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 49 66 2
        184 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3131 ordered_query4424
        First066Data.first066_mixed_map184 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 66 49 2
        17 1 29 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3148 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1172 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0177_2215 :
    rowColumnCheck integerGrams directData pair0177 2215 = true := by
  apply row_decoded_column integerGrams directData pair0177 pair2215
    2215 pair_query2215.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0177 pair2215
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0177 pair2215
      2 46 56 59 0
      0 0 0 0
      pair_query0177.permutations pair_query2215.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0177 pair2215
        177 2215 169 3 0 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0177 pair_query2215
        holo_map169 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 56 59 46
        185 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0190 ordered_query3999
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 56 46
        16 1 2 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query3798
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 56 59 2
        16 1 39 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3138 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 59 56 2
        185 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3141 ordered_query3754
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0178_0049 :
    rowColumnCheck integerGrams directData pair0178 49 = true := by
  apply row_decoded_column integerGrams directData pair0178 pair0049
    49 pair_query0049.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair0049
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0178 pair0049
      2 47 0 49 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query0178.permutations pair_query0049.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0178 pair0049
        178 49 153 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query0178 pair_query0049
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 49 47
        136 1 10 18 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query0134 ordered_query3330
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 0 47
        17 1 2 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query0183 ordered_query0047
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 0 49 2
        17 1 10 12 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query3149 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 49 0 2
        136 1 8 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query3198 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0320 (by decide +kernel))
  · exact scalar030_05

theorem coefficient_0178_0116 :
    rowColumnCheck integerGrams directData pair0178 116 = true := by
  apply row_decoded_column integerGrams directData pair0178 pair0116
    116 pair_query0116.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair0116
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0178 pair0116
      2 47 1 50 0
      0 0 0 0
      pair_query0178.permutations pair_query0116.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0178 pair0116
        178 116 153 2 1 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0178 pair_query0116
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 50 47
        128 1 20 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0135 ordered_query3397
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0818 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 50 1 47
        25 2 8 1 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0184 ordered_query0114
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 1 50 2
        25 2 10 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3150 ordered_query3352
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 50 1 2
        128 1 8 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3199 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0350 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0178_0178 :
    rowColumnCheck integerGrams directData pair0178 178 = true := by
  apply row_decoded_column integerGrams directData pair0178 pair0178
    178 pair_query0178.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair0178
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0178 pair0178
      2 47 2 47 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query0178.permutations pair_query0178.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0178 pair0178
        178 178 153 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query0178 pair_query0178
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 2 47 47
        0 0 2 47 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0136 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 47 2 47
        153 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0181 ordered_query0181
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 2 47 2
        153 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query3151 ordered_query3151
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 2 2
        0 0 47 2 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query3196 ordered_query0136
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3151 (by decide +kernel))
  · exact scalar030_07

theorem coefficient_0178_0243 :
    rowColumnCheck integerGrams directData pair0178 243 = true := by
  apply row_decoded_column integerGrams directData pair0178 pair0243
    243 pair_query0243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair0243
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0178 pair0243
      2 47 3 48 0
      0 0 0 0
      pair_query0178.permutations pair_query0243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0178 pair0243
        178 243 153 2 1 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0178 pair_query0243
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 3 48 47
        8 1 20 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0137 ordered_query3263
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0818 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 48 3 47
        145 2 8 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0182 ordered_query0248
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 3 48 2
        145 2 10 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3152 ordered_query3218
        mixed_map145 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 48 3 2
        8 1 8 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3197 ordered_query0203
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0350 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0178_0432 :
    rowColumnCheck integerGrams directData pair0178 432 = true := by
  apply row_decoded_column integerGrams directData pair0178 pair0432
    432 pair_query0432.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair0432
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0178 pair0432
      2 47 6 51 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0178.permutations pair_query0432.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0178 pair0432
        178 432 153 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0178 pair_query0432
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 6 51 47
        4 1 2 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0140 ordered_query3464
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 51 6 47
        157 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0185 ordered_query0449
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 6 51 2
        157 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3155 ordered_query3419
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 51 6 2
        4 1 8 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3200 ordered_query0404
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0332 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0178_0667 :
    rowColumnCheck integerGrams directData pair0178 667 = true := by
  apply row_decoded_column integerGrams directData pair0178 pair0667
    667 pair_query0667.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair0667
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0178 pair0667
      2 47 10 52 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0178.permutations pair_query0667.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0178 pair0667
        178 667 153 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0178 pair_query0667
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 10 52 47
        68 1 2 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0144 ordered_query3531
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 52 10 47
        221 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0186 ordered_query0717
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 10 52 2
        221 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3159 ordered_query3486
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 52 10 2
        68 1 8 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3201 ordered_query0672
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0332 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0178_0886 :
    rowColumnCheck integerGrams directData pair0178 886 = true := by
  apply row_decoded_column integerGrams directData pair0178 pair0886
    886 pair_query0886.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair0886
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0178 pair0886
      2 47 14 53 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0178.permutations pair_query0886.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0178 pair0886
        178 886 153 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0178 pair_query0886
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 14 53 47
        64 1 2 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0148 ordered_query3598
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 53 14 47
        217 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0187 ordered_query0985
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 14 53 2
        217 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3163 ordered_query3553
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 53 14 2
        64 1 8 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3202 ordered_query0940
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0332 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0178_1089 :
    rowColumnCheck integerGrams directData pair0178 1089 = true := by
  apply row_decoded_column integerGrams directData pair0178 pair1089
    1089 pair_query1089.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair1089
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0178 pair1089
      2 47 18 54 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0178.permutations pair_query1089.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0178 pair1089
        178 1089 153 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0178 pair_query1089
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 18 54 47
        2 1 2 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0152 ordered_query3665
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 54 18 47
        155 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0188 ordered_query1253
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 18 54 2
        155 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3167 ordered_query3620
        mixed_map155 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 54 18 2
        2 1 8 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3203 ordered_query1208
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0332 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0178_1405 :
    rowColumnCheck integerGrams directData pair0178 1405 = true := by
  apply row_decoded_column integerGrams directData pair0178 pair1405
    1405 pair_query1405.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair1405
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0178 pair1405
      2 47 25 55 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0178.permutations pair_query1405.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0178 pair1405
        178 1405 153 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0178 pair_query1405
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 25 55 47
        34 1 2 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0159 ordered_query3732
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 55 25 47
        187 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0189 ordered_query1722
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 25 55 2
        187 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3174 ordered_query3687
        mixed_map187 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 55 25 2
        34 1 8 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3204 ordered_query1677
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0332 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0178_1672 :
    rowColumnCheck integerGrams directData pair0178 1672 = true := by
  apply row_decoded_column integerGrams directData pair0178 pair1672
    1672 pair_query1672.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair1672
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0178 pair1672
      2 47 32 56 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0178.permutations pair_query1672.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0178 pair1672
        178 1672 153 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0178 pair_query1672
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 32 56 47
        32 1 2 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0166 ordered_query3799
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 56 32 47
        185 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0190 ordered_query2191
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 32 56 2
        185 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3181 ordered_query3754
        First066Data.first066_mixed_map185 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 56 32 2
        32 1 8 12 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3205 ordered_query2146
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0332 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0178_1835 :
    rowColumnCheck integerGrams directData pair0178 1835 = true := by
  apply row_decoded_column integerGrams directData pair0178 pair1835
    1835 pair_query1835.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair1835
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0178 pair1835
      2 47 37 59 0
      0 0 0 0
      pair_query0178.permutations pair_query1835.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0178 pair1835
        178 1835 153 2 1 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0178 pair_query1835
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 37 59 47
        137 2 1 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0171 ordered_query4000
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 59 37 47
        16 1 2 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0193 ordered_query2526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 37 59 2
        16 1 20 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3186 ordered_query3955
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0812 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 59 37 2
        137 2 20 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3208 ordered_query2481
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0178_1865 :
    rowColumnCheck integerGrams directData pair0178 1865 = true := by
  apply row_decoded_column integerGrams directData pair0178 pair1865
    1865 pair_query1865.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair1865
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0178 pair1865
      2 47 38 60 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0178.permutations pair_query1865.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0178 pair1865
        178 1865 153 2 1 12 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0178 pair_query1865
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 38 60 47
        129 2 8 25 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0172 ordered_query4067
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 60 38 47
        24 2 8 25 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0194 ordered_query2593
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 38 60 2
        24 2 20 19 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3187 ordered_query4022
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 60 38 2
        129 2 20 19 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3209 ordered_query2548
        mixed_map129 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0178_1890 :
    rowColumnCheck integerGrams directData pair0178 1890 = true := by
  apply row_decoded_column integerGrams directData pair0178 pair1890
    1890 pair_query1890.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair1890
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0178 pair1890
      2 47 39 57 0
      0 0 0 0
      pair_query0178.permutations pair_query1890.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0178 pair1890
        178 1890 153 2 1 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0178 pair_query1890
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 39 57 47
        1 1 2 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0173 ordered_query3866
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 57 39 47
        152 2 1 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0191 ordered_query2660
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 39 57 2
        152 2 20 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3188 ordered_query3821
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 57 39 2
        1 1 20 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3206 ordered_query2615
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0812 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0178_1918 :
    rowColumnCheck integerGrams directData pair0178 1918 = true := by
  apply row_decoded_column integerGrams directData pair0178 pair1918
    1918 pair_query1918.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0178 pair1918
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0178 pair1918
      2 47 40 58 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0178.permutations pair_query1918.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0178 pair1918
        178 1918 153 2 1 13 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0178 pair_query1918
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 40 58 47
        9 2 8 25 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0174 ordered_query3933
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 58 40 47
        144 2 8 25 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0192 ordered_query2727
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 40 58 2
        144 2 20 19 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3189 ordered_query3888
        First066Data.first066_mixed_map144 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 58 40 2
        9 2 20 19 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3207 ordered_query2682
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0179_0050 :
    rowColumnCheck integerGrams directData pair0179 50 = true := by
  apply row_decoded_column integerGrams directData pair0179 pair0050
    50 pair_query0050.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair0050
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0179 pair0050
      2 48 0 50 0
      0 0 0 0
      pair_query0179.permutations pair_query0050.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0179 pair0050
        179 50 145 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0179 pair_query0050
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 0 50 48
        136 1 10 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0134 ordered_query3398
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 50 0 48
        25 2 8 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0184 ordered_query0048
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 0 50 2
        25 2 17 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3216 ordered_query3352
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 50 0 2
        136 1 28 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3266 ordered_query0002
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1120 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0179_0115 :
    rowColumnCheck integerGrams directData pair0179 115 = true := by
  apply row_decoded_column integerGrams directData pair0179 pair0115
    115 pair_query0115.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0179 pair0115
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0179 pair0115
      2 48 1 49 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0179.permutations pair_query0115.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0179 pair0115
        179 115 145 2 8 9 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0179 pair_query0115
        holo_map145 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 1 49 48
        128 1 20 28 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0135 ordered_query3331
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0828 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 2 49 1 48
        17 1 2 1 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0183 ordered_query0115
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 1 49 2
        17 1 11 12 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query3217 ordered_query3285
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0452 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 49 1 2
        128 1 38 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query3265 ordered_query0069
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1550 (by decide +kernel))
  · exact scalar030_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
