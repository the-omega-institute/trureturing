/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/ColumnBatches/Batch001.coefficient_0281_1160
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Entries004Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Ordered004Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Entries008Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First017.Ordered017Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First018.Ordered018Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First019.Ordered019Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.MapsAndSupport020
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Ordered020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Scalars030
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Entries033Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Entries034Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.MapsAndSupport041
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Scalars047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.MapsAndSupport051
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Ordered051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Pairs051Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First051.Pairs051Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0281_1160 :
    rowColumnCheck integerGrams directData pair0281 1160 = true := by
  apply row_decoded_column integerGrams directData pair0281 pair1160
    1160 pair_query1160.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0281 pair1160
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0281 pair1160
      4 23 20 30 0
      0 0 0 0
      pair_query0281.permutations pair_query1160.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0281 pair1160
        281 1160 38 2 1 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0281 pair_query1160
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 30 23
        2 1 4 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query2033
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 30 20 23
        36 2 1 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0298 ordered_query1363
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 20 30 4
        36 2 20 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1561 ordered_query2014
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 30 20 4
        2 1 20 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1571 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0814 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0281_1212 :
    rowColumnCheck integerGrams directData pair0281 1212 = true := by
  apply row_decoded_column integerGrams directData pair0281 pair1212
    1212 pair_query1212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0281 pair1212
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0281 pair1212
      4 23 21 36 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0281.permutations pair_query1212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0281 pair1212
        281 1212 38 2 1 12 14
        1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0281 pair_query1212
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 21 36 23
        66 2 9 25 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0289 ordered_query2435
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 36 21 23
        100 2 8 25 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0304 ordered_query1430
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 21 36 4
        100 2 20 19 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1562 ordered_query2416
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 36 21 4
        66 2 20 18 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1577 ordered_query1411
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0578 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0281_1256 :
    rowColumnCheck integerGrams directData pair0281 1256 = true := by
  apply row_decoded_column integerGrams directData pair0281 pair1256
    1256 pair_query1256.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0281 pair1256
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0281 pair1256
      4 23 22 35 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0281.permutations pair_query1256.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0281 pair1256
        281 1256 38 2 1 13 14
        1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0281 pair_query1256
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 22 35 23
        70 2 8 25 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0290 ordered_query2368
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 35 22 23
        96 2 9 25 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0303 ordered_query1497
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 22 35 4
        96 2 20 18 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1563 ordered_query2349
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0578 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 35 22 4
        70 2 20 19 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1576 ordered_query1478
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0281_1931 :
    rowColumnCheck integerGrams directData pair0281 1931 = true := by
  apply row_decoded_column integerGrams directData pair0281 pair1931
    1931 pair_query1931.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0281 pair1931
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0281 pair1931
      4 23 41 45 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0281.permutations pair_query1931.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0281 pair1931
        281 1931 38 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0281 pair_query1931
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 45 23
        1 1 4 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query3038
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 45 41 23
        39 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0313 ordered_query2770
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 41 45 4
        39 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1582 ordered_query3019
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 45 41 4
        1 1 8 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1586 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0334 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0281_2146 :
    rowColumnCheck integerGrams directData pair0281 2146 = true := by
  apply row_decoded_column integerGrams directData pair0281 pair2146
    2146 pair_query2146.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0281 pair2146
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0281 pair2146
      4 23 51 55 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0281.permutations pair_query2146.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0281 pair2146
        281 2146 38 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0281 pair_query2146
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 55 23
        17 1 4 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query3708
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 55 51 23
        55 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0323 ordered_query3440
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 51 55 4
        55 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1592 ordered_query3689
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 55 51 4
        17 1 8 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1596 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0334 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0281_2261 :
    rowColumnCheck integerGrams directData pair0281 2261 = true := by
  apply row_decoded_column integerGrams directData pair0281 pair2261
    2261 pair_query2261.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0281 pair2261
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0281 pair2261
      4 23 61 65 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0281.permutations pair_query2261.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0281 pair2261
        281 2261 38 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0281 pair_query2261
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 65 23
        16 1 4 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query4378
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 65 61 23
        54 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0333 ordered_query4110
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 61 65 4
        54 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1602 ordered_query4359
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 65 61 4
        16 1 8 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1606 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0334 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0282_0093 :
    rowColumnCheck integerGrams directData pair0282 93 = true := by
  apply row_decoded_column integerGrams directData pair0282 pair0093
    93 pair_query0093.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair0093
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0282 pair0093
      4 24 1 27 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0282.permutations pair_query0093.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0282 pair0093
        282 93 46 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0282 pair_query0093
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 1 27 24
        12 2 10 12 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0269 ordered_query1833
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 1 24
        34 1 4 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query0091
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 1 27 4
        34 1 11 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1609 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0454 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 27 1 4
        12 2 3 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1635 ordered_query0071
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0085 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0282_0282 :
    rowColumnCheck integerGrams directData pair0282 282 = true := by
  apply row_decoded_column integerGrams directData pair0282 pair0282
    282 pair_query0282.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair0282
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0282 pair0282
      4 24 4 24 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0282.permutations pair_query0282.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0282 pair0282
        282 282 46 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0282 pair_query0282
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 24 24
        0 0 4 24 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query1632
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 24 4 24
        46 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0292 ordered_query0292
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 4 24 4
        46 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1612 ordered_query1612
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 24 4 4
        0 0 24 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1632 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1612 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0282_0343 :
    rowColumnCheck integerGrams directData pair0282 343 = true := by
  apply row_decoded_column integerGrams directData pair0282 pair0343
    343 pair_query0343.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair0343
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0282 pair0343
      4 24 5 23 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0282.permutations pair_query0343.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0282 pair0343
        282 343 46 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0282 pair_query0343
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 23 24
        8 1 1 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query1565
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 5 24
        38 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0291 ordered_query0359
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 5 23 4
        38 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1613 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 23 5 4
        8 1 15 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1631 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0611 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0282_0407 :
    rowColumnCheck integerGrams directData pair0282 407 = true := by
  apply row_decoded_column integerGrams directData pair0282 pair0407
    407 pair_query0407.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair0407
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0282 pair0407
      4 24 6 26 0
      0 0 0 0
      pair_query0282.permutations pair_query0407.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0282 pair0407
        282 407 46 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0282 pair_query0407
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 26 24
        136 1 1 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query1766
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 26 6 24
        166 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0294 ordered_query0426
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 6 26 4
        166 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1614 ordered_query1746
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 26 6 4
        136 1 25 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1634 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1011 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0282_0466 :
    rowColumnCheck integerGrams directData pair0282 466 = true := by
  apply row_decoded_column integerGrams directData pair0282 pair0466
    466 pair_query0466.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair0466
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0282 pair0466
      4 24 7 25 0
      0 0 0 0
      pair_query0282.permutations pair_query0466.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0282 pair0466
        282 466 46 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0282 pair_query0466
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 25 24
        128 1 1 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query1699
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 25 7 24
        174 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0293 ordered_query0493
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 7 25 4
        174 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1615 ordered_query1679
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 25 7 4
        128 1 35 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1633 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0282_0587 :
    rowColumnCheck integerGrams directData pair0282 587 = true := by
  apply row_decoded_column integerGrams directData pair0282 pair0587
    587 pair_query0587.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair0587
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0282 pair0587
      4 24 9 29 0
      0 0 0 0
      pair_query0282.permutations pair_query0587.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0282 pair0587
        282 587 46 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0282 pair_query0587
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 9 29 24
        72 2 24 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0277 ordered_query1967
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0684 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 9 24
        102 2 8 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0297 ordered_query0627
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 9 29 4
        102 2 11 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1617 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 29 9 4
        72 2 3 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1637 ordered_query0607
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0105 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0282_0808 :
    rowColumnCheck integerGrams directData pair0282 808 = true := by
  apply row_decoded_column integerGrams directData pair0282 pair0808
    808 pair_query0808.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair0808
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0282 pair0808
      4 24 13 28 0
      0 0 0 0
      pair_query0282.permutations pair_query0808.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0282 pair0808
        282 808 46 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0282 pair_query0808
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 13 28 24
        76 2 20 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0281 ordered_query1900
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 13 24
        98 2 9 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0296 ordered_query0895
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 13 28 4
        98 2 11 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1621 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 28 13 4
        76 2 3 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1636 ordered_query0875
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0109 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0282_1020 :
    rowColumnCheck integerGrams directData pair0282 1020 = true := by
  apply row_decoded_column integerGrams directData pair0282 pair1020
    1020 pair_query1020.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair1020
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0282 pair1020
      4 24 17 34 0
      0 0 0 0
      pair_query0282.permutations pair_query1020.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0282 pair1020
        282 1020 46 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0282 pair_query1020
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 17 34 24
        14 3 1 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0285 ordered_query2302
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 17 24
        32 1 4 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query1163
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 17 34 4
        32 1 21 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1625 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0854 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 34 17 4
        14 3 14 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1642 ordered_query1143
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0282_1161 :
    rowColumnCheck integerGrams directData pair0282 1161 = true := by
  apply row_decoded_column integerGrams directData pair0282 pair1161
    1161 pair_query1161.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0282 pair1161
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0282 pair1161
      4 24 20 31 0
      0 0 0 0
      pair_query0282.permutations pair_query1161.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0282 pair1161
        282 1161 46 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0282 pair_query1161
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 31 24
        2 1 4 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query2101
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 31 20 24
        44 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0299 ordered_query1364
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 20 31 4
        44 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1628 ordered_query2081
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 31 20 4
        2 1 21 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1639 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0854 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0283_0158 :
    rowColumnCheck integerGrams directData pair0283 158 = true := by
  apply row_decoded_column integerGrams directData pair0283 pair0158
    158 pair_query0158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair0158
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0283 pair0158
      4 25 2 27 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0283.permutations pair_query0158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0283 pair0158
        283 158 174 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0283 pair_query0158
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 2 27 25
        140 2 10 12 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0270 ordered_query1834
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 2 25
        34 1 4 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query0159
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 2 27 4
        34 1 12 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1677 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 27 2 4
        140 2 3 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1702 ordered_query0138
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0085 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0283_0283 :
    rowColumnCheck integerGrams directData pair0283 283 = true := by
  apply row_decoded_column integerGrams directData pair0283 pair0283
    283 pair_query0283.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair0283
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0283 pair0283
      4 25 4 25 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0283.permutations pair_query0283.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0283 pair0283
        283 283 174 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0283 pair_query0283
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 25 25
        0 0 4 25 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query1700
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 25 4 25
        174 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0293 ordered_query0293
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 4 25 4
        174 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1679 ordered_query1679
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 25 4 4
        0 0 25 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1700 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1679 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0283_0346 :
    rowColumnCheck integerGrams directData pair0283 346 = true := by
  apply row_decoded_column integerGrams directData pair0283 pair0346
    346 pair_query0346.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair0346
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0283 pair0346
      4 25 5 26 0
      0 0 0 0
      pair_query0283.permutations pair_query0346.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0283 pair0346
        283 346 174 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0283 pair_query0346
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 26 25
        8 1 1 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query1767
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 26 5 25
        166 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0294 ordered_query0360
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 5 26 4
        166 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1680 ordered_query1746
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 26 5 4
        8 1 25 11 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1701 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1011 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0283_0404 :
    rowColumnCheck integerGrams directData pair0283 404 = true := by
  apply row_decoded_column integerGrams directData pair0283 pair0404
    404 pair_query0404.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair0404
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0283 pair0404
      4 25 6 23 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0283.permutations pair_query0404.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0283 pair0404
        283 404 174 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0283 pair_query0404
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 23 25
        136 1 1 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query1566
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 6 25
        38 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0291 ordered_query0427
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 6 23 4
        38 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1681 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 23 6 4
        136 1 15 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1698 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0611 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0283_0465 :
    rowColumnCheck integerGrams directData pair0283 465 = true := by
  apply row_decoded_column integerGrams directData pair0283 pair0465
    465 pair_query0465.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair0465
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0283 pair0465
      4 25 7 24 0
      0 0 0 0
      pair_query0283.permutations pair_query0465.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0283 pair0465
        283 465 174 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0283 pair_query0465
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 24 25
        128 1 1 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query1633
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 24 7 25
        46 3 1 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0292 ordered_query0494
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 7 24 4
        46 3 9 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1682 ordered_query1612
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 24 7 4
        128 1 25 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1699 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1011 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0283_0644 :
    rowColumnCheck integerGrams directData pair0283 644 = true := by
  apply row_decoded_column integerGrams directData pair0283 pair0644
    644 pair_query0644.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair0644
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0283 pair0644
      4 25 10 29 0
      0 0 0 0
      pair_query0283.permutations pair_query0644.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0283 pair0644
        283 644 174 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0283 pair_query0644
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 10 29 25
        200 2 24 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0278 ordered_query1968
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0684 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 10 25
        102 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0297 ordered_query0695
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 10 29 4
        102 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1685 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 29 10 4
        200 2 3 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1704 ordered_query0674
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0105 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0283_0861 :
    rowColumnCheck integerGrams directData pair0283 861 = true := by
  apply row_decoded_column integerGrams directData pair0283 pair0861
    861 pair_query0861.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair0861
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0283 pair0861
      4 25 14 28 0
      0 0 0 0
      pair_query0283.permutations pair_query0861.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0283 pair0861
        283 861 174 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0283 pair_query0861
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 14 28 25
        204 2 20 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0282 ordered_query1901
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 14 25
        98 2 9 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0296 ordered_query0963
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 14 28 4
        98 2 12 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1689 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 28 14 4
        204 2 3 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1703 ordered_query0942
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0109 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0283_1069 :
    rowColumnCheck integerGrams directData pair0283 1069 = true := by
  apply row_decoded_column integerGrams directData pair0283 pair1069
    1069 pair_query1069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair1069
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0283 pair1069
      4 25 18 34 0
      0 0 0 0
      pair_query0283.permutations pair_query1069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0283 pair1069
        283 1069 174 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0283 pair_query1069
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 18 34 25
        142 3 1 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0286 ordered_query2303
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 18 25
        32 1 4 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query1231
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 18 34 4
        32 1 22 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1693 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0894 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 34 18 4
        142 3 14 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1709 ordered_query1210
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0283_1162 :
    rowColumnCheck integerGrams directData pair0283 1162 = true := by
  apply row_decoded_column integerGrams directData pair0283 pair1162
    1162 pair_query1162.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0283 pair1162
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0283 pair1162
      4 25 20 32 0
      0 0 0 0
      pair_query0283.permutations pair_query1162.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0283 pair1162
        283 1162 174 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0283 pair_query1162
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 32 25
        2 1 4 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query2169
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 32 20 25
        172 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0300 ordered_query1365
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 20 32 4
        172 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1695 ordered_query2148
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 32 20 4
        2 1 22 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1707 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0894 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0284_0222 :
    rowColumnCheck integerGrams directData pair0284 222 = true := by
  apply row_decoded_column integerGrams directData pair0284 pair0222
    222 pair_query0222.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair0222
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0284 pair0222
      4 26 3 27 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0284.permutations pair_query0222.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0284 pair0222
        284 222 166 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0284 pair_query0222
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 3 27 26
        132 2 10 12 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0271 ordered_query1835
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 3 26
        34 1 4 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query0227
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 3 27 4
        34 1 13 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1745 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 27 3 4
        132 2 3 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1769 ordered_query0205
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0085 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0284_0284 :
    rowColumnCheck integerGrams directData pair0284 284 = true := by
  apply row_decoded_column integerGrams directData pair0284 pair0284
    284 pair_query0284.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair0284
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0284 pair0284
      4 26 4 26 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0284.permutations pair_query0284.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0284 pair0284
        284 284 166 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0284 pair_query0284
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 26 26
        0 0 4 26 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query1768
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 26 4 26
        166 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0294 ordered_query0294
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 4 26 4
        166 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query1746 ordered_query1746
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 26 4 4
        0 0 26 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1768 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1746 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0284_0345 :
    rowColumnCheck integerGrams directData pair0284 345 = true := by
  apply row_decoded_column integerGrams directData pair0284 pair0345
    345 pair_query0345.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair0345
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0284 pair0345
      4 26 5 25 0
      0 0 0 0
      pair_query0284.permutations pair_query0345.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0284 pair0345
        284 345 166 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0284 pair_query0345
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 25 26
        8 1 1 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query1701
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 25 5 26
        174 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0293 ordered_query0361
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 5 25 4
        174 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1747 ordered_query1679
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 25 5 4
        8 1 35 11 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1767 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0284_0405 :
    rowColumnCheck integerGrams directData pair0284 405 = true := by
  apply row_decoded_column integerGrams directData pair0284 pair0405
    405 pair_query0405.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair0405
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0284 pair0405
      4 26 6 24 0
      0 0 0 0
      pair_query0284.permutations pair_query0405.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0284 pair0405
        284 405 166 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0284 pair_query0405
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 24 26
        136 1 1 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query1634
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 24 6 26
        46 3 1 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0292 ordered_query0428
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 6 24 4
        46 3 10 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1748 ordered_query1612
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 24 6 4
        136 1 35 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1766 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0284_0464 :
    rowColumnCheck integerGrams directData pair0284 464 = true := by
  apply row_decoded_column integerGrams directData pair0284 pair0464
    464 pair_query0464.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair0464
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0284 pair0464
      4 26 7 23 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0284.permutations pair_query0464.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0284 pair0464
        284 464 166 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0284 pair_query0464
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 23 26
        128 1 1 5 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query1567
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 7 26
        38 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0291 ordered_query0495
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 7 23 4
        38 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1749 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 23 7 4
        128 1 15 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query1765 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0611 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0284_0700 :
    rowColumnCheck integerGrams directData pair0284 700 = true := by
  apply row_decoded_column integerGrams directData pair0284 pair0700
    700 pair_query0700.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair0700
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0284 pair0700
      4 26 11 29 0
      0 0 0 0
      pair_query0284.permutations pair_query0700.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0284 pair0700
        284 700 166 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0284 pair_query0700
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 11 29 26
        192 2 24 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0279 ordered_query1969
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0684 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 11 26
        102 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0297 ordered_query0763
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 11 29 4
        102 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1753 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 29 11 4
        192 2 3 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1771 ordered_query0741
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0105 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0284_0913 :
    rowColumnCheck integerGrams directData pair0284 913 = true := by
  apply row_decoded_column integerGrams directData pair0284 pair0913
    913 pair_query0913.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair0913
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0284 pair0913
      4 26 15 28 0
      0 0 0 0
      pair_query0284.permutations pair_query0913.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0284 pair0913
        284 913 166 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0284 pair_query0913
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 15 28 26
        196 2 20 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0283 ordered_query1902
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 15 26
        98 2 9 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0296 ordered_query1031
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 15 28 4
        98 2 13 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1757 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 28 15 4
        196 2 3 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1770 ordered_query1009
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0109 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0284_1117 :
    rowColumnCheck integerGrams directData pair0284 1117 = true := by
  apply row_decoded_column integerGrams directData pair0284 pair1117
    1117 pair_query1117.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair1117
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0284 pair1117
      4 26 19 34 0
      0 0 0 0
      pair_query0284.permutations pair_query1117.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0284 pair1117
        284 1117 166 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0284 pair_query1117
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 19 34 26
        134 3 1 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0287 ordered_query2304
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 19 26
        32 1 4 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query1299
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 19 34 4
        32 1 23 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1761 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0934 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 34 19 4
        134 3 14 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1776 ordered_query1277
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0284_1163 :
    rowColumnCheck integerGrams directData pair0284 1163 = true := by
  apply row_decoded_column integerGrams directData pair0284 pair1163
    1163 pair_query1163.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0284 pair1163
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0284 pair1163
      4 26 20 33 0
      0 0 0 0
      pair_query0284.permutations pair_query1163.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0284 pair1163
        284 1163 166 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0284 pair_query1163
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 33 26
        2 1 4 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query2237
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 33 20 26
        164 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0301 ordered_query1366
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 20 33 4
        164 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1762 ordered_query2215
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 33 20 4
        2 1 23 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1775 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0934 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0285_0023 :
    rowColumnCheck integerGrams directData pair0285 23 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair0023
    23 pair_query0023.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair0023
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair0023
      4 27 0 23 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0285.permutations pair_query0023.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair0023
        285 23 34 1 4 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query0023
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 23 27
        4 1 10 5 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0268 ordered_query1568
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0405 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 0 27
        38 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0291 ordered_query0027
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 0 23 4
        38 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query1809 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 23 0 4
        4 1 15 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query1832 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0600 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0285_0090 :
    rowColumnCheck integerGrams directData pair0285 90 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair0090
    90 pair_query0090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair0090
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair0090
      4 27 1 24 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0285.permutations pair_query0090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair0090
        285 90 34 1 4 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query0090
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 1 24 27
        12 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0269 ordered_query1635
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 24 1 27
        46 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0292 ordered_query0094
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 1 24 4
        46 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1810 ordered_query1612
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 24 1 4
        12 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1833 ordered_query0071
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0285_0156 :
    rowColumnCheck integerGrams directData pair0285 156 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair0156
    156 pair_query0156.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair0156
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair0156
      4 27 2 25 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0285.permutations pair_query0156.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair0156
        285 156 34 1 4 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query0156
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 2 25 27
        140 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0270 ordered_query1702
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 25 2 27
        174 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0293 ordered_query0161
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 2 25 4
        174 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1811 ordered_query1679
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 25 2 4
        140 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1834 ordered_query0138
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0285_0221 :
    rowColumnCheck integerGrams directData pair0285 221 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair0221
    221 pair_query0221.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair0221
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair0221
      4 27 3 26 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0285.permutations pair_query0221.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair0221
        285 221 34 1 4 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query0221
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 3 26 27
        132 2 10 3 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0271 ordered_query1769
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 26 3 27
        166 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0294 ordered_query0228
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 3 26 4
        166 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1812 ordered_query1746
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 26 3 4
        132 2 12 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1835 ordered_query0205
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0337 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0285_0285 :
    rowColumnCheck integerGrams directData pair0285 285 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair0285
    285 pair_query0285.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair0285
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair0285
      4 27 4 27 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0285.permutations pair_query0285.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair0285
        285 285 34 1 4 4 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query0285
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 27 27
        0 0 4 27 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query1836
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 4 27
        34 1 4 4 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query0295
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 4 27 4
        34 1 14 14 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query1813 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 27 4 4
        0 0 27 4 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query1836 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1813 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0285_0528 :
    rowColumnCheck integerGrams directData pair0285 528 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair0528
    528 pair_query0528.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair0528
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair0528
      4 27 8 28 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0285.permutations pair_query0528.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair0528
        285 528 34 1 4 5 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query0528
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 28 27
        64 1 30 25 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0276 ordered_query1903
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 8 27
        98 2 9 8 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0296 ordered_query0563
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 8 28 4
        98 2 19 18 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query1817 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 28 8 4
        64 1 35 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1837 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1420 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0285_0755 :
    rowColumnCheck integerGrams directData pair0285 755 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair0755
    755 pair_query0755.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair0755
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair0755
      4 27 12 29 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0285.permutations pair_query0755.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair0755
        285 755 34 1 4 6 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query0755
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 29 27
        68 1 20 35 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0280 ordered_query1970
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0835 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 12 27
        102 2 8 9 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0297 ordered_query0831
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 12 29 4
        102 2 18 19 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query1821 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 29 12 4
        68 1 25 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query1838 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1030 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0285_0966 :
    rowColumnCheck integerGrams directData pair0285 966 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair0966
    966 pair_query0966.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair0966
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair0966
      4 27 16 30 0
      0 0 0 0
      pair_query0285.permutations pair_query0966.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair0966
        285 966 34 1 4 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query0966
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 16 30 27
        6 2 1 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0284 ordered_query2037
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 30 16 27
        36 2 1 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0298 ordered_query1099
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 16 30 4
        36 2 21 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1825 ordered_query2014
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 30 16 4
        6 2 21 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1839 ordered_query1076
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0285_1017 :
    rowColumnCheck integerGrams directData pair0285 1017 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair1017
    1017 pair_query1017.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair1017
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair1017
      4 27 17 31 0
      0 0 0 0
      pair_query0285.permutations pair_query1017.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair1017
        285 1017 34 1 4 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query1017
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 17 31 27
        14 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0285 ordered_query2104
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 31 17 27
        44 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0299 ordered_query1166
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 17 31 4
        44 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1826 ordered_query2081
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 31 17 4
        14 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1840 ordered_query1143
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0285_1067 :
    rowColumnCheck integerGrams directData pair0285 1067 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair1067
    1067 pair_query1067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair1067
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair1067
      4 27 18 32 0
      0 0 0 0
      pair_query0285.permutations pair_query1067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair1067
        285 1067 34 1 4 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query1067
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 18 32 27
        142 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0286 ordered_query2171
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 32 18 27
        172 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0300 ordered_query1233
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 18 32 4
        172 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1827 ordered_query2148
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 32 18 4
        142 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1841 ordered_query1210
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0285_1116 :
    rowColumnCheck integerGrams directData pair0285 1116 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair1116
    1116 pair_query1116.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair1116
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair1116
      4 27 19 33 0
      0 0 0 0
      pair_query0285.permutations pair_query1116.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair1116
        285 1116 34 1 4 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query1116
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 19 33 27
        134 3 1 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0287 ordered_query2238
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 33 19 27
        164 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0301 ordered_query1300
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 19 33 4
        164 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1828 ordered_query2215
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 33 19 4
        134 3 15 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1842 ordered_query1277
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0285_1164 :
    rowColumnCheck integerGrams directData pair0285 1164 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair1164
    1164 pair_query1164.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair1164
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair1164
      4 27 20 34 0
      0 0 0 0
      pair_query0285.permutations pair_query1164.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair1164
        285 1164 34 1 4 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query1164
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 34 27
        2 1 4 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query2305
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 20 27
        32 1 4 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query1367
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 20 34 4
        32 1 24 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1829 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0974 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 34 20 4
        2 1 24 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1843 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0974 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0285_1211 :
    rowColumnCheck integerGrams directData pair0285 1211 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair1211
    1211 pair_query1211.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair1211
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair1211
      4 27 21 35 0
      0 0 0 0
      pair_query0285.permutations pair_query1211.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair1211
        285 1211 34 1 4 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query1211
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 21 35 27
        66 2 9 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0289 ordered_query2372
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 35 21 27
        96 2 9 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0303 ordered_query1434
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 21 35 4
        96 2 23 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1830 ordered_query2349
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0662 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 35 21 4
        66 2 23 18 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1844 ordered_query1411
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0662 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0285_1257 :
    rowColumnCheck integerGrams directData pair0285 1257 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair1257
    1257 pair_query1257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair1257
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair1257
      4 27 22 36 0
      0 0 0 0
      pair_query0285.permutations pair_query1257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair1257
        285 1257 34 1 4 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query1257
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 22 36 27
        70 2 8 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0290 ordered_query2439
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 36 22 27
        100 2 8 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0304 ordered_query1501
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 22 36 4
        100 2 22 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1831 ordered_query2416
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 36 22 4
        70 2 22 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1845 ordered_query1478
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0285_1821 :
    rowColumnCheck integerGrams directData pair0285 1821 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair1821
    1821 pair_query1821.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair1821
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair1821
      4 27 37 45 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0285.permutations pair_query1821.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair1821
        285 1821 34 1 4 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query1821
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 45 27
        5 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0305 ordered_query3042
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 45 37 27
        39 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0313 ordered_query2506
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 37 45 4
        39 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1846 ordered_query3019
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 45 37 4
        5 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1854 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0285_2004 :
    rowColumnCheck integerGrams directData pair0285 2004 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair2004
    2004 pair_query2004.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair2004
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair2004
      4 27 44 46 0
      0 0 0 0
      pair_query0285.permutations pair_query2004.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair2004
        285 2004 34 1 4 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query2004
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 44 46 27
        7 3 0 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0312 ordered_query3109
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 46 44 27
        37 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0314 ordered_query2975
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 44 46 4
        37 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1853 ordered_query3086
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 46 44 4
        7 3 5 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1855 ordered_query2952
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0285_2076 :
    rowColumnCheck integerGrams directData pair0285 2076 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair2076
    2076 pair_query2076.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair2076
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair2076
      4 27 47 55 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0285.permutations pair_query2076.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair2076
        285 2076 34 1 4 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query2076
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 55 27
        21 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0315 ordered_query3712
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 55 47 27
        55 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0323 ordered_query3176
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 47 55 4
        55 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1856 ordered_query3689
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 55 47 4
        21 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1864 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0285_2189 :
    rowColumnCheck integerGrams directData pair0285 2189 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair2189
    2189 pair_query2189.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair2189
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair2189
      4 27 54 56 0
      0 0 0 0
      pair_query0285.permutations pair_query2189.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair2189
        285 2189 34 1 4 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query2189
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 54 56 27
        23 3 0 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0322 ordered_query3779
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 56 54 27
        53 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0324 ordered_query3645
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 54 56 4
        53 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1863 ordered_query3756
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 56 54 4
        23 3 5 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1865 ordered_query3622
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0285_2231 :
    rowColumnCheck integerGrams directData pair0285 2231 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair2231
    2231 pair_query2231.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair2231
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair2231
      4 27 57 65 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0285.permutations pair_query2231.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair2231
        285 2231 34 1 4 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query2231
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 65 27
        20 2 1 15 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0325 ordered_query4382
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 65 57 27
        54 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0333 ordered_query3846
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 57 65 4
        54 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query1866 ordered_query4359
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 65 57 4
        20 2 6 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query1874 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0178 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0285_2274 :
    rowColumnCheck integerGrams directData pair0285 2274 = true := by
  apply row_decoded_column integerGrams directData pair0285 pair2274
    2274 pair_query2274.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0285 pair2274
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0285 pair2274
      4 27 64 66 0
      0 0 0 0
      pair_query0285.permutations pair_query2274.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0285 pair2274
        285 2274 34 1 4 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0285 pair_query2274
        holo_map034 holo_dim1 holo_nums1
        entry_holo1_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 64 66 27
        22 3 0 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0332 ordered_query4449
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 66 64 27
        52 3 0 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0334 ordered_query4315
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 64 66 4
        52 3 5 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1873 ordered_query4426
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 66 64 4
        22 3 5 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1875 ordered_query4292
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0286_0029 :
    rowColumnCheck integerGrams directData pair0286 29 = true := by
  apply row_decoded_column integerGrams directData pair0286 pair0029
    29 pair_query0029.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair0029
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0286 pair0029
      4 28 0 29 0
      0 0 0 0
      pair_query0286.permutations pair_query0029.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0286 pair0029
        286 29 98 2 9 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0286 pair_query0029
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 29 28
        4 1 10 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0268 ordered_query1971
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 0 28
        102 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0297 ordered_query0028
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 0 29 4
        102 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1876 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 29 0 4
        4 1 25 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1905 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1000 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0286_0286 :
    rowColumnCheck integerGrams directData pair0286 286 = true := by
  apply row_decoded_column integerGrams directData pair0286 pair0286
    286 pair_query0286.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair0286
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0286 pair0286
      4 28 4 28 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0286.permutations pair_query0286.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0286 pair0286
        286 286 98 2 9 9 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0286 pair_query0286
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 28 28
        0 0 4 28 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query1904
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 4 28
        98 2 9 9 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0296 ordered_query0296
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 4 28 4
        98 2 18 18 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1880 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 28 4 4
        0 0 28 4 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1904 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1880 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0286_0527 :
    rowColumnCheck integerGrams directData pair0286 527 = true := by
  apply row_decoded_column integerGrams directData pair0286 pair0527
    527 pair_query0527.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair0527
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0286 pair0527
      4 28 8 27 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0286.permutations pair_query0527.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0286 pair0527
        286 527 98 2 9 8 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0286 pair_query0527
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 27 28
        64 1 30 35 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0276 ordered_query1837
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 8 28
        34 1 4 5 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query0564
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 8 27 4
        34 1 15 14 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1884 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 27 8 4
        64 1 25 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1903 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1020 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0286_0749 :
    rowColumnCheck integerGrams directData pair0286 749 = true := by
  apply row_decoded_column integerGrams directData pair0286 pair0749
    749 pair_query0749.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair0749
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0286 pair0749
      4 28 12 23 0
      0 0 0 0
      pair_query0286.permutations pair_query0749.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0286 pair0749
        286 749 98 2 9 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0286 pair_query0749
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 23 28
        68 1 20 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0280 ordered_query1569
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0805 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 12 28
        38 2 1 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0291 ordered_query0832
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 12 23 4
        38 2 18 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1888 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 23 12 4
        68 1 15 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1899 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0630 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0286_0804 :
    rowColumnCheck integerGrams directData pair0286 804 = true := by
  apply row_decoded_column integerGrams directData pair0286 pair0804
    804 pair_query0804.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair0804
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0286 pair0804
      4 28 13 24 0
      0 0 0 0
      pair_query0286.permutations pair_query0804.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0286 pair0804
        286 804 98 2 9 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0286 pair_query0804
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 13 24 28
        76 2 20 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0281 ordered_query1636
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 24 13 28
        46 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0292 ordered_query0899
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 13 24 4
        46 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1889 ordered_query1612
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 24 13 4
        76 2 12 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1900 ordered_query0875
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0286_0858 :
    rowColumnCheck integerGrams directData pair0286 858 = true := by
  apply row_decoded_column integerGrams directData pair0286 pair0858
    858 pair_query0858.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair0858
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0286 pair0858
      4 28 14 25 0
      0 0 0 0
      pair_query0286.permutations pair_query0858.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0286 pair0858
        286 858 98 2 9 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0286 pair_query0858
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 14 25 28
        204 2 20 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0282 ordered_query1703
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 25 14 28
        174 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0293 ordered_query0966
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 14 25 4
        174 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1890 ordered_query1679
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 25 14 4
        204 2 12 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1901 ordered_query0942
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0286_0911 :
    rowColumnCheck integerGrams directData pair0286 911 = true := by
  apply row_decoded_column integerGrams directData pair0286 pair0911
    911 pair_query0911.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair0911
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0286 pair0911
      4 28 15 26 0
      0 0 0 0
      pair_query0286.permutations pair_query0911.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0286 pair0911
        286 911 98 2 9 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0286 pair_query0911
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 15 26 28
        196 2 20 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0283 ordered_query1770
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0563 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 26 15 28
        166 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0294 ordered_query1033
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 15 26 4
        166 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1891 ordered_query1746
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 26 15 4
        196 2 12 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1902 ordered_query1009
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0361 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0286_0972 :
    rowColumnCheck integerGrams directData pair0286 972 = true := by
  apply row_decoded_column integerGrams directData pair0286 pair0972
    972 pair_query0972.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair0972
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0286 pair0972
      4 28 16 36 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0286.permutations pair_query0972.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0286 pair0972
        286 972 98 2 9 10 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0286 pair_query0972
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 16 36 28
        6 2 1 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0284 ordered_query2440
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 36 16 28
        100 2 8 24 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0304 ordered_query1100
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 16 36 4
        100 2 21 19 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1892 ordered_query2416
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 36 16 4
        6 2 22 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1912 ordered_query1076
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0286_1165 :
    rowColumnCheck integerGrams directData pair0286 1165 = true := by
  apply row_decoded_column integerGrams directData pair0286 pair1165
    1165 pair_query1165.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair1165
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0286 pair1165
      4 28 20 35 0
      0 0 0 0
      pair_query0286.permutations pair_query1165.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0286 pair1165
        286 1165 98 2 9 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0286 pair_query1165
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 35 28
        2 1 4 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query2373
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 35 20 28
        96 2 9 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0303 ordered_query1368
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 20 35 4
        96 2 22 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1896 ordered_query2349
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0634 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 35 20 4
        2 1 25 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1911 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1014 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0286_1210 :
    rowColumnCheck integerGrams directData pair0286 1210 = true := by
  apply row_decoded_column integerGrams directData pair0286 pair1210
    1210 pair_query1210.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair1210
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0286 pair1210
      4 28 21 34 0
      0 0 0 0
      pair_query0286.permutations pair_query1210.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0286 pair1210
        286 1210 98 2 9 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0286 pair_query1210
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 21 34 28
        66 2 9 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0289 ordered_query2306
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 21 28
        32 1 4 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query1435
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 21 34 4
        32 1 25 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1897 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 34 21 4
        66 2 22 18 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1910 ordered_query1411
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0634 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0286_1251 :
    rowColumnCheck integerGrams directData pair0286 1251 = true := by
  apply row_decoded_column integerGrams directData pair0286 pair1251
    1251 pair_query1251.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair1251
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0286 pair1251
      4 28 22 30 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query0286.permutations pair_query1251.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0286 pair1251
        286 1251 98 2 9 11 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0286 pair_query1251
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 22 30 28
        70 2 8 24 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0290 ordered_query2038
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 30 22 28
        36 2 1 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0298 ordered_query1502
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 22 30 4
        36 2 22 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1898 ordered_query2014
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 30 22 4
        70 2 21 19 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1906 ordered_query1478
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
  · exact scalar030_01

theorem coefficient_0286_1980 :
    rowColumnCheck integerGrams directData pair0286 1980 = true := by
  apply row_decoded_column integerGrams directData pair0286 pair1980
    1980 pair_query1980.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair1980
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0286 pair1980
      4 28 43 45 0
      0 0 0 0
      pair_query0286.permutations pair_query1980.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0286 pair1980
        286 1980 98 2 9 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0286 pair_query1980
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 45 28
        69 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0311 ordered_query3043
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 45 43 28
        39 3 0 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0313 ordered_query2909
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 43 45 4
        39 3 3 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1919 ordered_query3019
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 45 43 4
        69 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1921 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0286_2175 :
    rowColumnCheck integerGrams directData pair0286 2175 = true := by
  apply row_decoded_column integerGrams directData pair0286 pair2175
    2175 pair_query2175.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair2175
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0286 pair2175
      4 28 53 55 0
      0 0 0 0
      pair_query0286.permutations pair_query2175.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0286 pair2175
        286 2175 98 2 9 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0286 pair_query2175
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 55 28
        85 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0321 ordered_query3713
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 55 53 28
        55 3 0 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0323 ordered_query3579
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 53 55 4
        55 3 3 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1929 ordered_query3689
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 55 53 4
        85 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1931 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0286_2270 :
    rowColumnCheck integerGrams directData pair0286 2270 = true := by
  apply row_decoded_column integerGrams directData pair0286 pair2270
    2270 pair_query2270.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0286 pair2270
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0286 pair2270
      4 28 63 65 0
      0 0 0 0
      pair_query0286.permutations pair_query2270.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0286 pair2270
        286 2270 98 2 9 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0286 pair_query2270
        holo_map098 holo_dim2 holo_nums2
        entry_holo2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 63 65 28
        84 2 8 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0331 ordered_query4383
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 65 63 28
        54 3 0 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0333 ordered_query4249
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 63 65 4
        54 3 3 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1939 ordered_query4359
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 65 63 4
        84 2 6 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1941 ordered_query4225
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0187 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0287_0028 :
    rowColumnCheck integerGrams directData pair0287 28 = true := by
  apply row_decoded_column integerGrams directData pair0287 pair0028
    28 pair_query0028.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair0028
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0287 pair0028
      4 29 0 28 0
      0 0 0 0
      pair_query0287.permutations pair_query0028.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0287 pair0028
        287 28 102 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0287 pair_query0028
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 28 29
        4 1 10 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0268 ordered_query1905
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0425 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 0 29
        98 2 9 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0296 ordered_query0029
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 0 28 4
        98 2 17 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1943 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 28 0 4
        4 1 35 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1971 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1400 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0287_0287 :
    rowColumnCheck integerGrams directData pair0287 287 = true := by
  apply row_decoded_column integerGrams directData pair0287 pair0287
    287 pair_query0287.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair0287
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0287 pair0287
      4 29 4 29 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0287.permutations pair_query0287.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0287 pair0287
        287 287 102 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0287 pair_query0287
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 29 29
        0 0 4 29 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query1972
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 4 29
        102 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0297 ordered_query0297
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 4 29 4
        102 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query1947 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 29 4 4
        0 0 29 4 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query1972 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1947 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0287_0523 :
    rowColumnCheck integerGrams directData pair0287 523 = true := by
  apply row_decoded_column integerGrams directData pair0287 pair0523
    523 pair_query0523.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair0523
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0287 pair0523
      4 29 8 23 0
      0 0 0 0
      pair_query0287.permutations pair_query0523.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0287 pair0523
        287 523 102 2 8 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0287 pair_query0523
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 23 29
        64 1 30 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0276 ordered_query1570
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 8 29
        38 2 1 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0291 ordered_query0565
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 8 23 4
        38 2 19 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1951 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 23 8 4
        64 1 15 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1966 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0620 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0287_0582 :
    rowColumnCheck integerGrams directData pair0287 582 = true := by
  apply row_decoded_column integerGrams directData pair0287 pair0582
    582 pair_query0582.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair0582
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0287 pair0582
      4 29 9 24 0
      0 0 0 0
      pair_query0287.permutations pair_query0582.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0287 pair0582
        287 582 102 2 8 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0287 pair_query0582
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 9 24 29
        72 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0277 ordered_query1637
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 24 9 29
        46 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0292 ordered_query0632
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 9 24 4
        46 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1952 ordered_query1612
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 24 9 4
        72 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1967 ordered_query0607
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0287_0640 :
    rowColumnCheck integerGrams directData pair0287 640 = true := by
  apply row_decoded_column integerGrams directData pair0287 pair0640
    640 pair_query0640.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair0640
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0287 pair0640
      4 29 10 25 0
      0 0 0 0
      pair_query0287.permutations pair_query0640.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0287 pair0640
        287 640 102 2 8 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0287 pair_query0640
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 10 25 29
        200 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0278 ordered_query1704
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 25 10 29
        174 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0293 ordered_query0699
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 10 25 4
        174 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1953 ordered_query1679
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 25 10 4
        200 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1968 ordered_query0674
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0287_0697 :
    rowColumnCheck integerGrams directData pair0287 697 = true := by
  apply row_decoded_column integerGrams directData pair0287 pair0697
    697 pair_query0697.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair0697
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0287 pair0697
      4 29 11 26 0
      0 0 0 0
      pair_query0287.permutations pair_query0697.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0287 pair0697
        287 697 102 2 8 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0287 pair_query0697
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 11 26 29
        192 2 24 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0279 ordered_query1771
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0675 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 26 11 29
        166 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0294 ordered_query0766
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 11 26 4
        166 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1954 ordered_query1746
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 26 11 4
        192 2 12 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1969 ordered_query0741
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0357 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0287_0753 :
    rowColumnCheck integerGrams directData pair0287 753 = true := by
  apply row_decoded_column integerGrams directData pair0287 pair0753
    753 pair_query0753.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair0753
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0287 pair0753
      4 29 12 27 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0287.permutations pair_query0753.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0287 pair0753
        287 753 102 2 8 9 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0287 pair_query0753
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 27 29
        68 1 20 25 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0280 ordered_query1838
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0825 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 12 29
        34 1 4 6 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query0833
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 12 27 4
        34 1 16 14 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query1955 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0654 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 27 12 4
        68 1 35 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query1970 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1430 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0287_0971 :
    rowColumnCheck integerGrams directData pair0287 971 = true := by
  apply row_decoded_column integerGrams directData pair0287 pair0971
    971 pair_query0971.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair0971
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0287 pair0971
      4 29 16 35 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0287.permutations pair_query0971.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0287 pair0971
        287 971 102 2 8 10 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0287 pair_query0971
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 16 35 29
        6 2 1 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0284 ordered_query2374
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 35 16 29
        96 2 9 24 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0303 ordered_query1101
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 16 35 4
        96 2 21 18 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query1959 ordered_query2349
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0606 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 35 16 4
        6 2 23 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query1978 ordered_query1076
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0287_1166 :
    rowColumnCheck integerGrams directData pair0287 1166 = true := by
  apply row_decoded_column integerGrams directData pair0287 pair1166
    1166 pair_query1166.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair1166
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0287 pair1166
      4 29 20 36 0
      0 0 0 0
      pair_query0287.permutations pair_query1166.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0287 pair1166
        287 1166 102 2 8 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0287 pair_query1166
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 36 29
        2 1 4 36 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query2441
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 36 20 29
        100 2 8 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0304 ordered_query1369
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 20 36 4
        100 2 23 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1963 ordered_query2416
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 36 20 4
        2 1 26 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1979 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1054 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0287_1206 :
    rowColumnCheck integerGrams directData pair0287 1206 = true := by
  apply row_decoded_column integerGrams directData pair0287 pair1206
    1206 pair_query1206.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair1206
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0287 pair1206
      4 29 21 30 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0287.permutations pair_query1206.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0287 pair1206
        287 1206 102 2 8 11 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0287 pair_query1206
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 21 30 29
        66 2 9 24 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0289 ordered_query2039
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 30 21 29
        36 2 1 26 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0298 ordered_query1436
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 21 30 4
        36 2 23 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query1964 ordered_query2014
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 30 21 4
        66 2 21 18 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query1973 ordered_query1411
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0606 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_0287_1255 :
    rowColumnCheck integerGrams directData pair0287 1255 = true := by
  apply row_decoded_column integerGrams directData pair0287 pair1255
    1255 pair_query1255.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair1255
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0287 pair1255
      4 29 22 34 0
      0 0 0 0
      pair_query0287.permutations pair_query1255.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0287 pair1255
        287 1255 102 2 8 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0287 pair_query1255
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 22 34 29
        70 2 8 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0290 ordered_query2307
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 22 29
        32 1 4 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query1503
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 22 34 4
        32 1 26 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1965 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 34 22 4
        70 2 23 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1977 ordered_query1478
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0287_1956 :
    rowColumnCheck integerGrams directData pair0287 1956 = true := by
  apply row_decoded_column integerGrams directData pair0287 pair1956
    1956 pair_query1956.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair1956
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0287 pair1956
      4 29 42 45 0
      0 0 0 0
      pair_query0287.permutations pair_query1956.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0287 pair1956
        287 1956 102 2 8 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0287 pair_query1956
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 42 45 29
        65 2 9 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0310 ordered_query3044
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 45 42 29
        39 3 0 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0313 ordered_query2843
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 42 45 4
        39 3 4 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1985 ordered_query3019
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 45 42 4
        65 2 6 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1988 ordered_query2818
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0186 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0287_2161 :
    rowColumnCheck integerGrams directData pair0287 2161 = true := by
  apply row_decoded_column integerGrams directData pair0287 pair2161
    2161 pair_query2161.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair2161
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0287 pair2161
      4 29 52 55 0
      0 0 0 0
      pair_query0287.permutations pair_query2161.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0287 pair2161
        287 2161 102 2 8 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0287 pair_query2161
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 52 55 29
        81 2 9 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0320 ordered_query3714
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 55 52 29
        55 3 0 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0323 ordered_query3513
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 52 55 4
        55 3 4 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1995 ordered_query3689
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 55 52 4
        81 2 6 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1998 ordered_query3488
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0186 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0287_2266 :
    rowColumnCheck integerGrams directData pair0287 2266 = true := by
  apply row_decoded_column integerGrams directData pair0287 pair2266
    2266 pair_query2266.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0287 pair2266
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0287 pair2266
      4 29 62 65 0
      0 0 0 0
      pair_query0287.permutations pair_query2266.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0287 pair2266
        287 2266 102 2 8 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0287 pair_query2266
        holo_map102 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 62 65 29
        80 2 9 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0330 ordered_query4384
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0267 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 65 62 29
        54 3 0 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0333 ordered_query4183
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 62 65 4
        54 3 4 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2005 ordered_query4359
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 65 62 4
        80 2 6 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2008 ordered_query4158
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0186 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0288_0034 :
    rowColumnCheck integerGrams directData pair0288 34 = true := by
  apply row_decoded_column integerGrams directData pair0288 pair0034
    34 pair_query0034.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair0034
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0288 pair0034
      4 30 0 34 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query0288.permutations pair_query0034.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0288 pair0034
        288 34 36 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query0288 pair_query0034
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 34 30
        4 1 10 16 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query0268 ordered_query2308
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0416 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 0 30
        32 1 4 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query0302 ordered_query0030
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 0 34 4
        32 1 10 14 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query2010 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 34 0 4
        4 1 6 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query2044 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0240 (by decide +kernel))
  · exact scalar030_05

theorem coefficient_0288_0288 :
    rowColumnCheck integerGrams directData pair0288 288 = true := by
  apply row_decoded_column integerGrams directData pair0288 pair0288
    288 pair_query0288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair0288
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0288 pair0288
      4 30 4 30 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query0288.permutations pair_query0288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0288 pair0288
        288 288 36 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query0288 pair_query0288
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 30 30
        0 0 4 30 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0272 ordered_query2040
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 30 4 30
        36 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0298 ordered_query0298
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 4 30 4
        36 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query2014 ordered_query2014
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 30 4 4
        0 0 30 4 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query2040 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2014 (by decide +kernel))
  · exact scalar030_07

theorem coefficient_0288_0351 :
    rowColumnCheck integerGrams directData pair0288 351 = true := by
  apply row_decoded_column integerGrams directData pair0288 pair0351
    351 pair_query0351.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair0351
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0288 pair0351
      4 30 5 31 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0288.permutations pair_query0351.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0288 pair0351
        288 351 36 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0288 pair_query0351
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 31 30
        8 1 1 16 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query2107
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 31 5 30
        44 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0299 ordered_query0365
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 5 31 4
        44 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2015 ordered_query2081
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 31 5 4
        8 1 6 11 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2041 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0251 (by decide +kernel))
  · exact scalar063_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0288_0413 :
    rowColumnCheck integerGrams directData pair0288 413 = true := by
  apply row_decoded_column integerGrams directData pair0288 pair0413
    413 pair_query0413.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair0413
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0288 pair0413
      4 30 6 32 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0288.permutations pair_query0413.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0288 pair0413
        288 413 36 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0288 pair_query0413
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 32 30
        136 1 1 16 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query2174
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 32 6 30
        172 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0300 ordered_query0432
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 6 32 4
        172 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2016 ordered_query2148
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 32 6 4
        136 1 6 11 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2042 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0251 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0288_0474 :
    rowColumnCheck integerGrams directData pair0288 474 = true := by
  apply row_decoded_column integerGrams directData pair0288 pair0474
    474 pair_query0474.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair0474
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0288 pair0474
      4 30 7 33 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0288.permutations pair_query0474.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0288 pair0474
        288 474 36 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0288 pair_query0474
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 33 30
        128 1 1 16 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query2241
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 33 7 30
        164 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0301 ordered_query0499
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 7 33 4
        164 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2017 ordered_query2215
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 33 7 4
        128 1 6 11 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2043 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0251 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0288_0536 :
    rowColumnCheck integerGrams directData pair0288 536 = true := by
  apply row_decoded_column integerGrams directData pair0288 pair0536
    536 pair_query0536.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair0536
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0288 pair0536
      4 30 8 36 0
      0 0 0 0
      pair_query0288.permutations pair_query0536.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0288 pair0536
        288 536 36 2 1 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0288 pair_query0536
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 36 30
        64 1 30 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0276 ordered_query2442
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1216 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 36 8 30
        100 2 8 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0304 ordered_query0566
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 8 36 4
        100 2 10 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2018 ordered_query2416
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 36 8 4
        64 1 6 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2046 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0288_0761 :
    rowColumnCheck integerGrams directData pair0288 761 = true := by
  apply row_decoded_column integerGrams directData pair0288 pair0761
    761 pair_query0761.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair0761
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0288 pair0761
      4 30 12 35 0
      0 0 0 0
      pair_query0288.permutations pair_query0761.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0288 pair0761
        288 761 36 2 1 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0288 pair_query0761
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 35 30
        68 1 20 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0280 ordered_query2375
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0816 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 35 12 30
        96 2 9 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0303 ordered_query0834
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 12 35 4
        96 2 10 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2022 ordered_query2349
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 35 12 4
        68 1 6 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2045 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0270 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0288_0963 :
    rowColumnCheck integerGrams directData pair0288 963 = true := by
  apply row_decoded_column integerGrams directData pair0288 pair0963
    963 pair_query0963.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair0963
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0288 pair0963
      4 30 16 27 0
      0 0 0 0
      pair_query0288.permutations pair_query0963.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0288 pair0963
        288 963 36 2 1 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0288 pair_query0963
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 16 27 30
        6 2 1 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0284 ordered_query1839
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 16 30
        34 1 4 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query1102
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 16 27 4
        34 1 30 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2026 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 27 16 4
        6 2 24 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2037 ordered_query1076
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0288_1153 :
    rowColumnCheck integerGrams directData pair0288 1153 = true := by
  apply row_decoded_column integerGrams directData pair0288 pair1153
    1153 pair_query1153.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair1153
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0288 pair1153
      4 30 20 23 0
      0 0 0 0
      pair_query0288.permutations pair_query1153.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0288 pair1153
        288 1153 36 2 1 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0288 pair_query1153
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 23 30
        2 1 4 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query1571
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 20 30
        38 2 1 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0291 ordered_query1370
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 20 23 4
        38 2 24 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2030 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 23 20 4
        2 1 30 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2033 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0288_1205 :
    rowColumnCheck integerGrams directData pair0288 1205 = true := by
  apply row_decoded_column integerGrams directData pair0288 pair1205
    1205 pair_query1205.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair1205
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0288 pair1205
      4 30 21 29 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0288.permutations pair_query1205.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0288 pair1205
        288 1205 36 2 1 13 14
        1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0288 pair_query1205
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 21 29 30
        66 2 9 21 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0289 ordered_query1973
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 21 30
        102 2 8 21 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0297 ordered_query1437
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 21 29 4
        102 2 24 19 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2031 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 29 21 4
        66 2 24 18 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2039 ordered_query1411
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0690 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0288_1249 :
    rowColumnCheck integerGrams directData pair0288 1249 = true := by
  apply row_decoded_column integerGrams directData pair0288 pair1249
    1249 pair_query1249.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair1249
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0288 pair1249
      4 30 22 28 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0288.permutations pair_query1249.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0288 pair1249
        288 1249 36 2 1 12 14
        1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0288 pair_query1249
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 22 28 30
        70 2 8 21 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0290 ordered_query1906
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 22 30
        98 2 9 21 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0296 ordered_query1504
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 22 28 4
        98 2 24 18 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2032 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0690 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 28 22 4
        70 2 24 19 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2038 ordered_query1478
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0288_1932 :
    rowColumnCheck integerGrams directData pair0288 1932 = true := by
  apply row_decoded_column integerGrams directData pair0288 pair1932
    1932 pair_query1932.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair1932
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0288 pair1932
      4 30 41 46 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0288.permutations pair_query1932.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0288 pair1932
        288 1932 36 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0288 pair_query1932
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 46 30
        1 1 4 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query3112
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 46 41 30
        37 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0314 ordered_query2777
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 41 46 4
        37 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2051 ordered_query3086
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 46 41 4
        1 1 9 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2056 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0374 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0288_2147 :
    rowColumnCheck integerGrams directData pair0288 2147 = true := by
  apply row_decoded_column integerGrams directData pair0288 pair2147
    2147 pair_query2147.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair2147
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0288 pair2147
      4 30 51 56 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0288.permutations pair_query2147.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0288 pair2147
        288 2147 36 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0288 pair_query2147
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 56 30
        17 1 4 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query3782
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 56 51 30
        53 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0324 ordered_query3447
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 51 56 4
        53 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2061 ordered_query3756
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 56 51 4
        17 1 9 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2066 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0374 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0288_2262 :
    rowColumnCheck integerGrams directData pair0288 2262 = true := by
  apply row_decoded_column integerGrams directData pair0288 pair2262
    2262 pair_query2262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0288 pair2262
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0288 pair2262
      4 30 61 66 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0288.permutations pair_query2262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0288 pair2262
        288 2262 36 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0288 pair_query2262
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 66 30
        16 1 4 19 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query4452
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 66 61 30
        52 3 0 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0334 ordered_query4117
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 61 66 4
        52 3 1 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2071 ordered_query4426
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 66 61 4
        16 1 9 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2076 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0374 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0289_0100 :
    rowColumnCheck integerGrams directData pair0289 100 = true := by
  apply row_decoded_column integerGrams directData pair0289 pair0100
    100 pair_query0100.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0289 pair0100
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0289 pair0100
      4 31 1 34 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0289.permutations pair_query0100.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0289 pair0100
        289 100 44 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0289 pair_query0100
        holo_map044 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 1 34 31
        12 2 10 13 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0269 ordered_query2309
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 1 31
        32 1 4 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query0098
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 1 34 4
        32 1 11 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2078 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0454 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 34 1 4
        12 2 4 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2111 ordered_query0071
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0113 (by decide +kernel))
  · exact scalar030_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0289_0289 :
    rowColumnCheck integerGrams directData pair0289 289 = true := by
  apply row_decoded_column integerGrams directData pair0289 pair0289
    289 pair_query0289.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0289 pair0289
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0289 pair0289
      4 31 4 31 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0289.permutations pair_query0289.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0289 pair0289
        289 289 44 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0289 pair_query0289
        holo_map044 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 31 31
        0 0 4 31 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query2108
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 31 4 31
        44 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0299 ordered_query0299
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 4 31 4
        44 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2081 ordered_query2081
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 31 4 4
        0 0 31 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2108 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2081 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0289_0350 :
    rowColumnCheck integerGrams directData pair0289 350 = true := by
  apply row_decoded_column integerGrams directData pair0289 pair0350
    350 pair_query0350.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0289 pair0350
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0289 pair0350
      4 31 5 30 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0289.permutations pair_query0350.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0289 pair0350
        289 350 44 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0289 pair_query0350
        holo_map044 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 30 31
        8 1 1 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query2041
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 30 5 31
        36 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0298 ordered_query0366
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 5 30 4
        36 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2082 ordered_query2014
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 30 5 4
        8 1 16 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2107 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0651 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0289_0414 :
    rowColumnCheck integerGrams directData pair0289 414 = true := by
  apply row_decoded_column integerGrams directData pair0289 pair0414
    414 pair_query0414.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0289 pair0414
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0289 pair0414
      4 31 6 33 0
      0 0 0 0
      pair_query0289.permutations pair_query0414.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0289 pair0414
        289 414 44 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0289 pair_query0414
        holo_map044 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 33 31
        136 1 1 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query2242
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 33 6 31
        164 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0301 ordered_query0433
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 6 33 4
        164 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2083 ordered_query2215
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 33 6 4
        136 1 26 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2110 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1051 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0289_0473 :
    rowColumnCheck integerGrams directData pair0289 473 = true := by
  apply row_decoded_column integerGrams directData pair0289 pair0473
    473 pair_query0473.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0289 pair0473
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0289 pair0473
      4 31 7 32 0
      0 0 0 0
      pair_query0289.permutations pair_query0473.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0289 pair0473
        289 473 44 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0289 pair_query0473
        holo_map044 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 32 31
        128 1 1 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query2175
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 32 7 31
        172 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0300 ordered_query0500
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 7 32 4
        172 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2084 ordered_query2148
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 32 7 4
        128 1 36 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2109 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1451 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0289_0594 :
    rowColumnCheck integerGrams directData pair0289 594 = true := by
  apply row_decoded_column integerGrams directData pair0289 pair0594
    594 pair_query0594.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0289 pair0594
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0289 pair0594
      4 31 9 36 0
      0 0 0 0
      pair_query0289.permutations pair_query0594.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0289 pair0594
        289 594 44 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0289 pair_query0594
        holo_map044 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 9 36 31
        72 2 24 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0277 ordered_query2443
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0685 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 36 9 31
        100 2 8 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0304 ordered_query0634
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 9 36 4
        100 2 11 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2086 ordered_query2416
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 36 9 4
        72 2 4 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2113 ordered_query0607
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0133 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0289_0815 :
    rowColumnCheck integerGrams directData pair0289 815 = true := by
  apply row_decoded_column integerGrams directData pair0289 pair0815
    815 pair_query0815.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0289 pair0815
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0289 pair0815
      4 31 13 35 0
      0 0 0 0
      pair_query0289.permutations pair_query0815.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0289 pair0815
        289 815 44 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0289 pair_query0815
        holo_map044 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 13 35 31
        76 2 20 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0281 ordered_query2376
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 35 13 31
        96 2 9 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0303 ordered_query0902
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 13 35 4
        96 2 11 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2090 ordered_query2349
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 35 13 4
        76 2 4 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2112 ordered_query0875
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0289_1013 :
    rowColumnCheck integerGrams directData pair0289 1013 = true := by
  apply row_decoded_column integerGrams directData pair0289 pair1013
    1013 pair_query1013.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0289 pair1013
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0289 pair1013
      4 31 17 27 0
      0 0 0 0
      pair_query0289.permutations pair_query1013.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0289 pair1013
        289 1013 44 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0289 pair_query1013
        holo_map044 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 17 27 31
        14 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0285 ordered_query1840
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 17 31
        34 1 4 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query1170
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 17 27 4
        34 1 31 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2094 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 27 17 4
        14 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2104 ordered_query1143
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0289_1154 :
    rowColumnCheck integerGrams directData pair0289 1154 = true := by
  apply row_decoded_column integerGrams directData pair0289 pair1154
    1154 pair_query1154.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0289 pair1154
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0289 pair1154
      4 31 20 24 0
      0 0 0 0
      pair_query0289.permutations pair_query1154.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0289 pair1154
        289 1154 44 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0289 pair_query1154
        holo_map044 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 24 31
        2 1 4 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query1639
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 24 20 31
        46 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0292 ordered_query1371
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 20 24 4
        46 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2097 ordered_query1612
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 24 20 4
        2 1 31 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2101 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1254 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0290_0165 :
    rowColumnCheck integerGrams directData pair0290 165 = true := by
  apply row_decoded_column integerGrams directData pair0290 pair0165
    165 pair_query0165.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0290 pair0165
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0290 pair0165
      4 32 2 34 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0290.permutations pair_query0165.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0290 pair0165
        290 165 172 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0290 pair_query0165
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 2 34 32
        140 2 10 13 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0270 ordered_query2310
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 2 32
        32 1 4 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query0166
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 2 34 4
        32 1 12 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2146 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 34 2 4
        140 2 4 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2178 ordered_query0138
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0113 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0290_0290 :
    rowColumnCheck integerGrams directData pair0290 290 = true := by
  apply row_decoded_column integerGrams directData pair0290 pair0290
    290 pair_query0290.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0290 pair0290
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0290 pair0290
      4 32 4 32 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0290.permutations pair_query0290.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0290 pair0290
        290 290 172 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0290 pair_query0290
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 32 32
        0 0 4 32 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query2176
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 32 4 32
        172 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0300 ordered_query0300
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 4 32 4
        172 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2148 ordered_query2148
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 32 4 4
        0 0 32 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2176 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2148 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0290_0353 :
    rowColumnCheck integerGrams directData pair0290 353 = true := by
  apply row_decoded_column integerGrams directData pair0290 pair0353
    353 pair_query0353.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0290 pair0353
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0290 pair0353
      4 32 5 33 0
      0 0 0 0
      pair_query0290.permutations pair_query0353.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0290 pair0353
        290 353 172 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0290 pair_query0353
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 33 32
        8 1 1 36 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query2243
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 33 5 32
        164 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0301 ordered_query0367
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 5 33 4
        164 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2149 ordered_query2215
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 33 5 4
        8 1 26 11 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2177 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1051 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0290_0411 :
    rowColumnCheck integerGrams directData pair0290 411 = true := by
  apply row_decoded_column integerGrams directData pair0290 pair0411
    411 pair_query0411.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0290 pair0411
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0290 pair0411
      4 32 6 30 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0290.permutations pair_query0411.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0290 pair0411
        290 411 172 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0290 pair_query0411
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 30 32
        136 1 1 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query2042
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 30 6 32
        36 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0298 ordered_query0434
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 6 30 4
        36 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2150 ordered_query2014
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 30 6 4
        136 1 16 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2174 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0651 (by decide +kernel))
  · exact scalar030_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0290_0472 :
    rowColumnCheck integerGrams directData pair0290 472 = true := by
  apply row_decoded_column integerGrams directData pair0290 pair0472
    472 pair_query0472.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0290 pair0472
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0290 pair0472
      4 32 7 31 0
      0 0 0 0
      pair_query0290.permutations pair_query0472.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0290 pair0472
        290 472 172 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0290 pair_query0472
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 31 32
        128 1 1 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query2109
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 31 7 32
        44 3 1 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0299 ordered_query0501
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 7 31 4
        44 3 9 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2151 ordered_query2081
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 31 7 4
        128 1 26 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2175 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1051 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0290_0651 :
    rowColumnCheck integerGrams directData pair0290 651 = true := by
  apply row_decoded_column integerGrams directData pair0290 pair0651
    651 pair_query0651.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0290 pair0651
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0290 pair0651
      4 32 10 36 0
      0 0 0 0
      pair_query0290.permutations pair_query0651.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0290 pair0651
        290 651 172 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0290 pair_query0651
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 10 36 32
        200 2 24 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0278 ordered_query2444
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0685 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 36 10 32
        100 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0304 ordered_query0702
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 10 36 4
        100 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2154 ordered_query2416
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 36 10 4
        200 2 4 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2180 ordered_query0674
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0133 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0290_0868 :
    rowColumnCheck integerGrams directData pair0290 868 = true := by
  apply row_decoded_column integerGrams directData pair0290 pair0868
    868 pair_query0868.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0290 pair0868
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0290 pair0868
      4 32 14 35 0
      0 0 0 0
      pair_query0290.permutations pair_query0868.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0290 pair0868
        290 868 172 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0290 pair_query0868
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 14 35 32
        204 2 20 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0282 ordered_query2377
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 35 14 32
        96 2 9 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0303 ordered_query0970
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 14 35 4
        96 2 12 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2158 ordered_query2349
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 35 14 4
        204 2 4 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2179 ordered_query0942
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0290_1062 :
    rowColumnCheck integerGrams directData pair0290 1062 = true := by
  apply row_decoded_column integerGrams directData pair0290 pair1062
    1062 pair_query1062.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0290 pair1062
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0290 pair1062
      4 32 18 27 0
      0 0 0 0
      pair_query0290.permutations pair_query1062.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0290 pair1062
        290 1062 172 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0290 pair_query1062
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 18 27 32
        142 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0286 ordered_query1841
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 18 32
        34 1 4 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query1238
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 18 27 4
        34 1 32 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2162 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 27 18 4
        142 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2171 ordered_query1210
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0290_1155 :
    rowColumnCheck integerGrams directData pair0290 1155 = true := by
  apply row_decoded_column integerGrams directData pair0290 pair1155
    1155 pair_query1155.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0290 pair1155
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0290 pair1155
      4 32 20 25 0
      0 0 0 0
      pair_query0290.permutations pair_query1155.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0290 pair1155
        290 1155 172 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0290 pair_query1155
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 25 32
        2 1 4 22 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query1707
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 25 20 32
        174 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0293 ordered_query1372
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 20 25 4
        174 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2164 ordered_query1679
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 25 20 4
        2 1 32 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2169 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1294 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0291_0229 :
    rowColumnCheck integerGrams directData pair0291 229 = true := by
  apply row_decoded_column integerGrams directData pair0291 pair0229
    229 pair_query0229.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0291 pair0229
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0291 pair0229
      4 33 3 34 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0291.permutations pair_query0229.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0291 pair0229
        291 229 164 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0291 pair_query0229
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 3 34 33
        132 2 10 13 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0271 ordered_query2311
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0293 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 3 33
        32 1 4 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query0234
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 3 34 4
        32 1 13 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2214 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 34 3 4
        132 2 4 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2245 ordered_query0205
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0113 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0291_0291 :
    rowColumnCheck integerGrams directData pair0291 291 = true := by
  apply row_decoded_column integerGrams directData pair0291 pair0291
    291 pair_query0291.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0291 pair0291
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0291 pair0291
      4 33 4 33 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0291.permutations pair_query0291.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0291 pair0291
        291 291 164 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0291 pair_query0291
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 33 33
        0 0 4 33 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query2244
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 33 4 33
        164 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0301 ordered_query0301
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 4 33 4
        164 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2215 ordered_query2215
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 33 4 4
        0 0 33 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2244 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2215 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0291_0352 :
    rowColumnCheck integerGrams directData pair0291 352 = true := by
  apply row_decoded_column integerGrams directData pair0291 pair0352
    352 pair_query0352.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0291 pair0352
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0291 pair0352
      4 33 5 32 0
      0 0 0 0
      pair_query0291.permutations pair_query0352.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0291 pair0352
        291 352 164 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0291 pair_query0352
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 32 33
        8 1 1 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query2177
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 32 5 33
        172 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0300 ordered_query0368
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 5 32 4
        172 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2216 ordered_query2148
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 32 5 4
        8 1 36 11 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2243 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1451 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0291_0412 :
    rowColumnCheck integerGrams directData pair0291 412 = true := by
  apply row_decoded_column integerGrams directData pair0291 pair0412
    412 pair_query0412.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0291 pair0412
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0291 pair0412
      4 33 6 31 0
      0 0 0 0
      pair_query0291.permutations pair_query0412.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0291 pair0412
        291 412 164 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0291 pair_query0412
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 31 33
        136 1 1 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query2110
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 31 6 33
        44 3 1 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0299 ordered_query0435
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 6 31 4
        44 3 10 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2217 ordered_query2081
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 31 6 4
        136 1 36 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2242 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1451 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0291_0471 :
    rowColumnCheck integerGrams directData pair0291 471 = true := by
  apply row_decoded_column integerGrams directData pair0291 pair0471
    471 pair_query0471.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0291 pair0471
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0291 pair0471
      4 33 7 30 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0291.permutations pair_query0471.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0291 pair0471
        291 471 164 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0291 pair_query0471
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 30 33
        128 1 1 6 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query2043
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 30 7 33
        36 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0298 ordered_query0502
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 7 30 4
        36 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2218 ordered_query2014
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 30 7 4
        128 1 16 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2241 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0651 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0291_0707 :
    rowColumnCheck integerGrams directData pair0291 707 = true := by
  apply row_decoded_column integerGrams directData pair0291 pair0707
    707 pair_query0707.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0291 pair0707
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0291 pair0707
      4 33 11 36 0
      0 0 0 0
      pair_query0291.permutations pair_query0707.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0291 pair0707
        291 707 164 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0291 pair_query0707
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 11 36 33
        192 2 24 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0279 ordered_query2445
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0685 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 36 11 33
        100 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0304 ordered_query0770
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 11 36 4
        100 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2222 ordered_query2416
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 36 11 4
        192 2 4 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2247 ordered_query0741
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0133 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0291_0920 :
    rowColumnCheck integerGrams directData pair0291 920 = true := by
  apply row_decoded_column integerGrams directData pair0291 pair0920
    920 pair_query0920.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0291 pair0920
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0291 pair0920
      4 33 15 35 0
      0 0 0 0
      pair_query0291.permutations pair_query0920.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0291 pair0920
        291 920 164 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0291 pair_query0920
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 15 35 33
        196 2 20 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0283 ordered_query2378
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0573 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 35 15 33
        96 2 9 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0303 ordered_query1038
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 15 35 4
        96 2 13 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2226 ordered_query2349
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 35 15 4
        196 2 4 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2246 ordered_query1009
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0137 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0291_1110 :
    rowColumnCheck integerGrams directData pair0291 1110 = true := by
  apply row_decoded_column integerGrams directData pair0291 pair1110
    1110 pair_query1110.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0291 pair1110
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0291 pair1110
      4 33 19 27 0
      0 0 0 0
      pair_query0291.permutations pair_query1110.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0291 pair1110
        291 1110 164 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0291 pair_query1110
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 19 27 33
        134 3 1 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0287 ordered_query1842
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 19 33
        34 1 4 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query1306
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 19 27 4
        34 1 33 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2230 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1334 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 27 19 4
        134 3 16 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2238 ordered_query1277
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0291_1156 :
    rowColumnCheck integerGrams directData pair0291 1156 = true := by
  apply row_decoded_column integerGrams directData pair0291 pair1156
    1156 pair_query1156.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0291 pair1156
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0291 pair1156
      4 33 20 26 0
      0 0 0 0
      pair_query0291.permutations pair_query1156.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0291 pair1156
        291 1156 164 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0291 pair_query1156
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 26 33
        2 1 4 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query1775
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 26 20 33
        166 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0294 ordered_query1373
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 20 26 4
        166 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2231 ordered_query1746
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 26 20 4
        2 1 33 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2237 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1334 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0292_0030 :
    rowColumnCheck integerGrams directData pair0292 30 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair0030
    30 pair_query0030.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair0030
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair0030
      4 34 0 30 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0292.permutations pair_query0030.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair0030
        292 30 32 1 4 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query0030
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 30 34
        4 1 10 6 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0268 ordered_query2044
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 30 0 34
        36 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0298 ordered_query0034
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 0 30 4
        36 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query2278 ordered_query2014
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 30 0 4
        4 1 16 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query2308 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0640 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0292_0097 :
    rowColumnCheck integerGrams directData pair0292 97 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair0097
    97 pair_query0097.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair0097
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair0097
      4 34 1 31 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0292.permutations pair_query0097.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair0097
        292 97 32 1 4 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query0097
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 1 31 34
        12 2 10 4 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0269 ordered_query2111
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 31 1 34
        44 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0299 ordered_query0101
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 1 31 4
        44 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2279 ordered_query2081
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 31 1 4
        12 2 13 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2309 ordered_query0071
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0365 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0292_0163 :
    rowColumnCheck integerGrams directData pair0292 163 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair0163
    163 pair_query0163.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair0163
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair0163
      4 34 2 32 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0292.permutations pair_query0163.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair0163
        292 163 32 1 4 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query0163
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 2 32 34
        140 2 10 4 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0270 ordered_query2178
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 32 2 34
        172 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0300 ordered_query0168
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 2 32 4
        172 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2280 ordered_query2148
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 32 2 4
        140 2 13 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2310 ordered_query0138
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0365 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0292_0228 :
    rowColumnCheck integerGrams directData pair0292 228 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair0228
    228 pair_query0228.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair0228
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair0228
      4 34 3 33 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0292.permutations pair_query0228.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair0228
        292 228 32 1 4 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query0228
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 3 33 34
        132 2 10 4 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0271 ordered_query2245
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 33 3 34
        164 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0301 ordered_query0235
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 3 33 4
        164 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2281 ordered_query2215
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 33 3 4
        132 2 13 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2311 ordered_query0205
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0365 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0292_0292 :
    rowColumnCheck integerGrams directData pair0292 292 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair0292
    292 pair_query0292.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair0292
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair0292
      4 34 4 34 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0292.permutations pair_query0292.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair0292
        292 292 32 1 4 4 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query0292
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 34 34
        0 0 4 34 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query2312
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 4 34
        32 1 4 4 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query0302
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 4 34 4
        32 1 14 14 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query2282 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 34 4 4
        0 0 34 4 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query2312 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2282 (by decide +kernel))
  · exact scalar057_06

theorem coefficient_0292_0535 :
    rowColumnCheck integerGrams directData pair0292 535 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair0535
    535 pair_query0535.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair0535
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair0535
      4 34 8 35 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0292.permutations pair_query0535.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair0535
        292 535 32 1 4 5 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query0535
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 35 34
        64 1 30 26 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0276 ordered_query2379
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 35 8 34
        96 2 9 8 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0303 ordered_query0570
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 8 35 4
        96 2 19 18 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query2286 ordered_query2349
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 35 8 4
        64 1 36 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2313 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1460 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0292_0762 :
    rowColumnCheck integerGrams directData pair0292 762 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair0762
    762 pair_query0762.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair0762
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair0762
      4 34 12 36 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0292.permutations pair_query0762.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair0762
        292 762 32 1 4 6 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query0762
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 36 34
        68 1 20 36 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0280 ordered_query2446
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0836 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 36 12 34
        100 2 8 9 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0304 ordered_query0838
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 12 36 4
        100 2 18 19 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query2290 ordered_query2416
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 36 12 4
        68 1 26 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2314 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1070 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0292_0959 :
    rowColumnCheck integerGrams directData pair0292 959 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair0959
    959 pair_query0959.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair0959
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair0959
      4 34 16 23 0
      0 0 0 0
      pair_query0292.permutations pair_query0959.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair0959
        292 959 32 1 4 10 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query0959
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 16 23 34
        6 2 1 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0284 ordered_query1575
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 16 34
        38 2 1 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0291 ordered_query1106
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 16 23 4
        38 2 25 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2294 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 23 16 4
        6 2 25 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2301 ordered_query1076
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0292_1010 :
    rowColumnCheck integerGrams directData pair0292 1010 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair1010
    1010 pair_query1010.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair1010
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair1010
      4 34 17 24 0
      0 0 0 0
      pair_query0292.permutations pair_query1010.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair1010
        292 1010 32 1 4 11 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query1010
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 17 24 34
        14 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0285 ordered_query1642
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 24 17 34
        46 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0292 ordered_query1173
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 17 24 4
        46 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2295 ordered_query1612
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 24 17 4
        14 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2302 ordered_query1143
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0292_1060 :
    rowColumnCheck integerGrams directData pair0292 1060 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair1060
    1060 pair_query1060.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair1060
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair1060
      4 34 18 25 0
      0 0 0 0
      pair_query0292.permutations pair_query1060.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair1060
        292 1060 32 1 4 12 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query1060
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 18 25 34
        142 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0286 ordered_query1709
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 25 18 34
        174 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0293 ordered_query1240
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 18 25 4
        174 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2296 ordered_query1679
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 25 18 4
        142 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2303 ordered_query1210
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0292_1109 :
    rowColumnCheck integerGrams directData pair0292 1109 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair1109
    1109 pair_query1109.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair1109
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair1109
      4 34 19 26 0
      0 0 0 0
      pair_query0292.permutations pair_query1109.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair1109
        292 1109 32 1 4 13 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query1109
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 19 26 34
        134 3 1 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0287 ordered_query1776
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 26 19 34
        166 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0294 ordered_query1307
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 19 26 4
        166 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2297 ordered_query1746
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 26 19 4
        134 3 17 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2304 ordered_query1277
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0292_1157 :
    rowColumnCheck integerGrams directData pair0292 1157 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair1157
    1157 pair_query1157.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair1157
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair1157
      4 34 20 27 0
      0 0 0 0
      pair_query0292.permutations pair_query1157.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair1157
        292 1157 32 1 4 14 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query1157
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 27 34
        2 1 4 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query1843
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 20 34
        34 1 4 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query1374
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 20 27 4
        34 1 34 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2298 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 27 20 4
        2 1 34 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2305 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1374 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0292_1204 :
    rowColumnCheck integerGrams directData pair0292 1204 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair1204
    1204 pair_query1204.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair1204
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair1204
      4 34 21 28 0
      0 0 0 0
      pair_query0292.permutations pair_query1204.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair1204
        292 1204 32 1 4 15 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query1204
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 21 28 34
        66 2 9 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0289 ordered_query1910
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 21 34
        98 2 9 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0296 ordered_query1441
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 21 28 4
        98 2 27 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2299 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0774 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 28 21 4
        66 2 27 18 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2306 ordered_query1411
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0774 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0292_1250 :
    rowColumnCheck integerGrams directData pair0292 1250 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair1250
    1250 pair_query1250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair1250
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair1250
      4 34 22 29 0
      0 0 0 0
      pair_query0292.permutations pair_query1250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair1250
        292 1250 32 1 4 16 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query1250
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 22 29 34
        70 2 8 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0290 ordered_query1977
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 22 34
        102 2 8 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0297 ordered_query1508
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 22 29 4
        102 2 26 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2300 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 29 22 4
        70 2 26 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2307 ordered_query1478
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0292_1822 :
    rowColumnCheck integerGrams directData pair0292 1822 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair1822
    1822 pair_query1822.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair1822
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair1822
      4 34 37 46 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0292.permutations pair_query1822.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair1822
        292 1822 32 1 4 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query1822
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 46 34
        5 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0305 ordered_query3116
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 46 37 34
        37 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0314 ordered_query2513
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 37 46 4
        37 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2315 ordered_query3086
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 46 37 4
        5 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2324 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0292_2003 :
    rowColumnCheck integerGrams directData pair0292 2003 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair2003
    2003 pair_query2003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair2003
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair2003
      4 34 44 45 0
      0 0 0 0
      pair_query0292.permutations pair_query2003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair2003
        292 2003 32 1 4 17 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query2003
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 44 45 34
        7 3 0 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0312 ordered_query3049
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 45 44 34
        39 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0313 ordered_query2982
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 44 45 4
        39 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2322 ordered_query3019
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 45 44 4
        7 3 6 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2323 ordered_query2952
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0292_2077 :
    rowColumnCheck integerGrams directData pair0292 2077 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair2077
    2077 pair_query2077.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair2077
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair2077
      4 34 47 56 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0292.permutations pair_query2077.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair2077
        292 2077 32 1 4 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query2077
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 56 34
        21 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0315 ordered_query3786
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 56 47 34
        53 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0324 ordered_query3183
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 47 56 4
        53 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2325 ordered_query3756
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 56 47 4
        21 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2334 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0292_2188 :
    rowColumnCheck integerGrams directData pair0292 2188 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair2188
    2188 pair_query2188.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair2188
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair2188
      4 34 54 55 0
      0 0 0 0
      pair_query0292.permutations pair_query2188.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair2188
        292 2188 32 1 4 18 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query2188
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 54 55 34
        23 3 0 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0322 ordered_query3719
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 55 54 34
        55 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0323 ordered_query3652
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 54 55 4
        55 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2332 ordered_query3689
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 55 54 4
        23 3 6 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2333 ordered_query3622
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0292_2232 :
    rowColumnCheck integerGrams directData pair0292 2232 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair2232
    2232 pair_query2232.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair2232
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair2232
      4 34 57 66 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0292.permutations pair_query2232.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair2232
        292 2232 32 1 4 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query2232
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 66 34
        20 2 1 16 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0325 ordered_query4456
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 66 57 34
        52 3 0 7 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0334 ordered_query3853
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 57 66 4
        52 3 2 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2335 ordered_query4426
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 66 57 4
        20 2 7 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2344 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0206 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0292_2273 :
    rowColumnCheck integerGrams directData pair0292 2273 = true := by
  apply row_decoded_column integerGrams directData pair0292 pair2273
    2273 pair_query2273.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0292 pair2273
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0292 pair2273
      4 34 64 65 0
      0 0 0 0
      pair_query0292.permutations pair_query2273.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0292 pair2273
        292 2273 32 1 4 19 20
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo1 pair_query0292 pair_query2273
        holo_map032 holo_dim1 holo_nums1
        entry_holo1_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 64 65 34
        22 3 0 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0332 ordered_query4389
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 65 64 34
        54 3 0 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0333 ordered_query4322
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 64 65 4
        54 3 6 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2342 ordered_query4359
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 65 64 4
        22 3 6 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2343 ordered_query4292
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0119 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0293_0036 :
    rowColumnCheck integerGrams directData pair0293 36 = true := by
  apply row_decoded_column integerGrams directData pair0293 pair0036
    36 pair_query0036.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair0036
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0293 pair0036
      4 35 0 36 0
      0 0 0 0
      pair_query0293.permutations pair_query0036.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0293 pair0036
        293 36 96 2 9 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0293 pair_query0036
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 36 35
        4 1 10 36 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0268 ordered_query2447
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 36 0 35
        100 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0304 ordered_query0035
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 0 36 4
        100 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2345 ordered_query2416
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 36 0 4
        4 1 26 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2381 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1040 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0293_0293 :
    rowColumnCheck integerGrams directData pair0293 293 = true := by
  apply row_decoded_column integerGrams directData pair0293 pair0293
    293 pair_query0293.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair0293
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0293 pair0293
      4 35 4 35 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0293.permutations pair_query0293.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0293 pair0293
        293 293 96 2 9 9 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0293 pair_query0293
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 35 35
        0 0 4 35 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query2380
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 35 4 35
        96 2 9 9 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0303 ordered_query0303
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 4 35 4
        96 2 18 18 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query2349 ordered_query2349
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 35 4 4
        0 0 35 4 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2380 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2349 (by decide +kernel))
  · exact scalar047_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0293_0534 :
    rowColumnCheck integerGrams directData pair0293 534 = true := by
  apply row_decoded_column integerGrams directData pair0293 pair0534
    534 pair_query0534.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair0534
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0293 pair0534
      4 35 8 34 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0293.permutations pair_query0534.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0293 pair0534
        293 534 96 2 9 8 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0293 pair_query0534
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 34 35
        64 1 30 36 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0276 ordered_query2313
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 8 35
        32 1 4 5 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query0571
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 8 34 4
        32 1 15 14 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query2353 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 34 8 4
        64 1 26 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2379 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1060 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0293_0756 :
    rowColumnCheck integerGrams directData pair0293 756 = true := by
  apply row_decoded_column integerGrams directData pair0293 pair0756
    756 pair_query0756.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair0756
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0293 pair0756
      4 35 12 30 0
      0 0 0 0
      pair_query0293.permutations pair_query0756.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0293 pair0756
        293 756 96 2 9 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0293 pair_query0756
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 30 35
        68 1 20 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0280 ordered_query2045
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0806 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 30 12 35
        36 2 1 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0298 ordered_query0839
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 12 30 4
        36 2 18 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2357 ordered_query2014
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 30 12 4
        68 1 16 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2375 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0670 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0293_0811 :
    rowColumnCheck integerGrams directData pair0293 811 = true := by
  apply row_decoded_column integerGrams directData pair0293 pair0811
    811 pair_query0811.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair0811
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0293 pair0811
      4 35 13 31 0
      0 0 0 0
      pair_query0293.permutations pair_query0811.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0293 pair0811
        293 811 96 2 9 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0293 pair_query0811
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 13 31 35
        76 2 20 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0281 ordered_query2112
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 31 13 35
        44 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0299 ordered_query0906
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 13 31 4
        44 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2358 ordered_query2081
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 31 13 4
        76 2 13 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2376 ordered_query0875
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0293_0865 :
    rowColumnCheck integerGrams directData pair0293 865 = true := by
  apply row_decoded_column integerGrams directData pair0293 pair0865
    865 pair_query0865.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair0865
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0293 pair0865
      4 35 14 32 0
      0 0 0 0
      pair_query0293.permutations pair_query0865.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0293 pair0865
        293 865 96 2 9 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0293 pair_query0865
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 14 32 35
        204 2 20 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0282 ordered_query2179
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 32 14 35
        172 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0300 ordered_query0973
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 14 32 4
        172 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2359 ordered_query2148
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 32 14 4
        204 2 13 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2377 ordered_query0942
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0293_0918 :
    rowColumnCheck integerGrams directData pair0293 918 = true := by
  apply row_decoded_column integerGrams directData pair0293 pair0918
    918 pair_query0918.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair0918
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0293 pair0918
      4 35 15 33 0
      0 0 0 0
      pair_query0293.permutations pair_query0918.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0293 pair0918
        293 918 96 2 9 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0293 pair_query0918
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 15 33 35
        196 2 20 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0283 ordered_query2246
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0564 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 33 15 35
        164 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0301 ordered_query1040
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 15 33 4
        164 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2360 ordered_query2215
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 33 15 4
        196 2 13 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2378 ordered_query1009
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0389 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0293_0965 :
    rowColumnCheck integerGrams directData pair0293 965 = true := by
  apply row_decoded_column integerGrams directData pair0293 pair0965
    965 pair_query0965.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair0965
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0293 pair0965
      4 35 16 29 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0293.permutations pair_query0965.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0293 pair0965
        293 965 96 2 9 11 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0293 pair_query0965
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 16 29 35
        6 2 1 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0284 ordered_query1978
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 16 35
        102 2 8 20 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0297 ordered_query1107
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 16 29 4
        102 2 25 19 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query2361 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 29 16 4
        6 2 26 10 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2374 ordered_query1076
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0293_1158 :
    rowColumnCheck integerGrams directData pair0293 1158 = true := by
  apply row_decoded_column integerGrams directData pair0293 pair1158
    1158 pair_query1158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair1158
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0293 pair1158
      4 35 20 28 0
      0 0 0 0
      pair_query0293.permutations pair_query1158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0293 pair1158
        293 1158 96 2 9 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0293 pair_query1158
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 28 35
        2 1 4 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query1911
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 20 35
        98 2 9 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0296 ordered_query1375
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 20 28 4
        98 2 26 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2365 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0746 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 28 20 4
        2 1 35 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2373 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1414 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0293_1203 :
    rowColumnCheck integerGrams directData pair0293 1203 = true := by
  apply row_decoded_column integerGrams directData pair0293 pair1203
    1203 pair_query1203.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair1203
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0293 pair1203
      4 35 21 27 0
      0 0 0 0
      pair_query0293.permutations pair_query1203.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0293 pair1203
        293 1203 96 2 9 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0293 pair_query1203
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 21 27 35
        66 2 9 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0289 ordered_query1844
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 21 35
        34 1 4 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query1442
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 21 27 4
        34 1 35 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2366 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 27 21 4
        66 2 26 18 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2372 ordered_query1411
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0746 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0293_1244 :
    rowColumnCheck integerGrams directData pair0293 1244 = true := by
  apply row_decoded_column integerGrams directData pair0293 pair1244
    1244 pair_query1244.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair1244
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0293 pair1244
      4 35 22 23 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0293.permutations pair_query1244.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0293 pair1244
        293 1244 96 2 9 10 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0293 pair_query1244
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 22 23 35
        70 2 8 20 28
        (-1) 1 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0290 ordered_query1576
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 22 35
        38 2 1 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0291 ordered_query1509
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 22 23 4
        38 2 26 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2367 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 23 22 4
        70 2 25 19 28
        1 (-1) 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query2368 ordered_query1478
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_0293_1981 :
    rowColumnCheck integerGrams directData pair0293 1981 = true := by
  apply row_decoded_column integerGrams directData pair0293 pair1981
    1981 pair_query1981.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair1981
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0293 pair1981
      4 35 43 46 0
      0 0 0 0
      pair_query0293.permutations pair_query1981.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0293 pair1981
        293 1981 96 2 9 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0293 pair_query1981
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 46 35
        69 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0311 ordered_query3117
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 46 43 35
        37 3 0 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0314 ordered_query2916
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 43 46 4
        37 3 3 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2388 ordered_query3086
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 46 43 4
        69 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2391 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0293_2176 :
    rowColumnCheck integerGrams directData pair0293 2176 = true := by
  apply row_decoded_column integerGrams directData pair0293 pair2176
    2176 pair_query2176.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair2176
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0293 pair2176
      4 35 53 56 0
      0 0 0 0
      pair_query0293.permutations pair_query2176.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0293 pair2176
        293 2176 96 2 9 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0293 pair_query2176
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 56 35
        85 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0321 ordered_query3787
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 56 53 35
        53 3 0 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0324 ordered_query3586
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 53 56 4
        53 3 3 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2398 ordered_query3756
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 56 53 4
        85 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2401 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0293_2271 :
    rowColumnCheck integerGrams directData pair0293 2271 = true := by
  apply row_decoded_column integerGrams directData pair0293 pair2271
    2271 pair_query2271.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0293 pair2271
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0293 pair2271
      4 35 63 66 0
      0 0 0 0
      pair_query0293.permutations pair_query2271.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0293 pair2271
        293 2271 96 2 9 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0293 pair_query2271
        holo_map096 holo_dim2 holo_nums2
        entry_holo2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 63 66 35
        84 2 8 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0331 ordered_query4457
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 66 63 35
        52 3 0 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0334 ordered_query4256
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 63 66 4
        52 3 3 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2408 ordered_query4426
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 66 63 4
        84 2 7 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2411 ordered_query4225
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0215 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0294_0035 :
    rowColumnCheck integerGrams directData pair0294 35 = true := by
  apply row_decoded_column integerGrams directData pair0294 pair0035
    35 pair_query0035.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair0035
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0294 pair0035
      4 36 0 35 0
      0 0 0 0
      pair_query0294.permutations pair_query0035.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0294 pair0035
        294 35 100 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0294 pair_query0035
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 35 36
        4 1 10 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0268 ordered_query2381
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0426 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 35 0 36
        96 2 9 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0303 ordered_query0036
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 0 35 4
        96 2 17 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2412 ordered_query2349
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 35 0 4
        4 1 36 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2447 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1440 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0294_0294 :
    rowColumnCheck integerGrams directData pair0294 294 = true := by
  apply row_decoded_column integerGrams directData pair0294 pair0294
    294 pair_query0294.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair0294
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0294 pair0294
      4 36 4 36 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0294.permutations pair_query0294.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0294 pair0294
        294 294 100 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0294 pair_query0294
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 36 36
        0 0 4 36 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query2448
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 36 4 36
        100 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0304 ordered_query0304
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 4 36 4
        100 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query2416 ordered_query2416
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 36 4 4
        0 0 36 4 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2448 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2416 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0294_0530 :
    rowColumnCheck integerGrams directData pair0294 530 = true := by
  apply row_decoded_column integerGrams directData pair0294 pair0530
    530 pair_query0530.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair0530
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0294 pair0530
      4 36 8 30 0
      0 0 0 0
      pair_query0294.permutations pair_query0530.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0294 pair0530
        294 530 100 2 8 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0294 pair_query0530
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 30 36
        64 1 30 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0276 ordered_query2046
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 30 8 36
        36 2 1 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0298 ordered_query0572
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 8 30 4
        36 2 19 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2420 ordered_query2014
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 30 8 4
        64 1 16 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2442 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0660 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0294_0589 :
    rowColumnCheck integerGrams directData pair0294 589 = true := by
  apply row_decoded_column integerGrams directData pair0294 pair0589
    589 pair_query0589.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair0589
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0294 pair0589
      4 36 9 31 0
      0 0 0 0
      pair_query0294.permutations pair_query0589.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0294 pair0589
        294 589 100 2 8 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0294 pair_query0589
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 9 31 36
        72 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0277 ordered_query2113
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 31 9 36
        44 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0299 ordered_query0639
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 9 31 4
        44 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2421 ordered_query2081
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 31 9 4
        72 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2443 ordered_query0607
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0294_0647 :
    rowColumnCheck integerGrams directData pair0294 647 = true := by
  apply row_decoded_column integerGrams directData pair0294 pair0647
    647 pair_query0647.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair0647
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0294 pair0647
      4 36 10 32 0
      0 0 0 0
      pair_query0294.permutations pair_query0647.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0294 pair0647
        294 647 100 2 8 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0294 pair_query0647
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 10 32 36
        200 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0278 ordered_query2180
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 32 10 36
        172 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0300 ordered_query0706
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 10 32 4
        172 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2422 ordered_query2148
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 32 10 4
        200 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2444 ordered_query0674
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0294_0704 :
    rowColumnCheck integerGrams directData pair0294 704 = true := by
  apply row_decoded_column integerGrams directData pair0294 pair0704
    704 pair_query0704.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair0704
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0294 pair0704
      4 36 11 33 0
      0 0 0 0
      pair_query0294.permutations pair_query0704.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0294 pair0704
        294 704 100 2 8 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0294 pair_query0704
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 11 33 36
        192 2 24 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0279 ordered_query2247
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0676 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 33 11 36
        164 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0301 ordered_query0773
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 11 33 4
        164 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2423 ordered_query2215
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 33 11 4
        192 2 13 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2445 ordered_query0741
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0385 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0294_0760 :
    rowColumnCheck integerGrams directData pair0294 760 = true := by
  apply row_decoded_column integerGrams directData pair0294 pair0760
    760 pair_query0760.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair0760
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0294 pair0760
      4 36 12 34 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0294.permutations pair_query0760.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0294 pair0760
        294 760 100 2 8 9 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0294 pair_query0760
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 34 36
        68 1 20 26 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0280 ordered_query2314
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0826 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 12 36
        32 1 4 6 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query0840
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 12 34 4
        32 1 16 14 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query2424 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0654 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 34 12 4
        68 1 36 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2446 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1470 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0294_0964 :
    rowColumnCheck integerGrams directData pair0294 964 = true := by
  apply row_decoded_column integerGrams directData pair0294 pair0964
    964 pair_query0964.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair0964
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0294 pair0964
      4 36 16 28 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0294.permutations pair_query0964.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0294 pair0964
        294 964 100 2 8 11 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0294 pair_query0964
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 16 28 36
        6 2 1 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0284 ordered_query1912
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 16 36
        98 2 9 20 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0296 ordered_query1108
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 16 28 4
        98 2 25 18 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query2428 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0718 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 28 16 4
        6 2 27 10 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2440 ordered_query1076
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0294_1159 :
    rowColumnCheck integerGrams directData pair0294 1159 = true := by
  apply row_decoded_column integerGrams directData pair0294 pair1159
    1159 pair_query1159.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair1159
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0294 pair1159
      4 36 20 29 0
      0 0 0 0
      pair_query0294.permutations pair_query1159.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0294 pair1159
        294 1159 100 2 8 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0294 pair_query1159
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 29 36
        2 1 4 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query1979
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 20 36
        102 2 8 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0297 ordered_query1376
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 20 29 4
        102 2 27 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2432 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 29 20 4
        2 1 36 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2441 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1454 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0294_1199 :
    rowColumnCheck integerGrams directData pair0294 1199 = true := by
  apply row_decoded_column integerGrams directData pair0294 pair1199
    1199 pair_query1199.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair1199
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0294 pair1199
      4 36 21 23 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query0294.permutations pair_query1199.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0294 pair1199
        294 1199 100 2 8 10 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0294 pair_query1199
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 21 23 36
        66 2 9 20 28
        (-1) 1 (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0289 ordered_query1577
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 21 36
        38 2 1 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0291 ordered_query1443
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 21 23 4
        38 2 27 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2433 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 23 21 4
        66 2 25 18 28
        1 (-1) (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query2435 ordered_query1411
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0718 (by decide +kernel))
  · exact scalar030_01

theorem coefficient_0294_1248 :
    rowColumnCheck integerGrams directData pair0294 1248 = true := by
  apply row_decoded_column integerGrams directData pair0294 pair1248
    1248 pair_query1248.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair1248
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0294 pair1248
      4 36 22 27 0
      0 0 0 0
      pair_query0294.permutations pair_query1248.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0294 pair1248
        294 1248 100 2 8 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0294 pair_query1248
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 22 27 36
        70 2 8 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0290 ordered_query1845
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 22 36
        34 1 4 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query1510
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 22 27 4
        34 1 36 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2434 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1454 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 27 22 4
        70 2 27 19 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2439 ordered_query1478
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0294_1957 :
    rowColumnCheck integerGrams directData pair0294 1957 = true := by
  apply row_decoded_column integerGrams directData pair0294 pair1957
    1957 pair_query1957.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair1957
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0294 pair1957
      4 36 42 46 0
      0 0 0 0
      pair_query0294.permutations pair_query1957.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0294 pair1957
        294 1957 100 2 8 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0294 pair_query1957
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 42 46 36
        65 2 9 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0310 ordered_query3118
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 46 42 36
        37 3 0 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0314 ordered_query2850
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 42 46 4
        37 3 4 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2454 ordered_query3086
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 46 42 4
        65 2 7 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2458 ordered_query2818
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0294_2162 :
    rowColumnCheck integerGrams directData pair0294 2162 = true := by
  apply row_decoded_column integerGrams directData pair0294 pair2162
    2162 pair_query2162.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair2162
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0294 pair2162
      4 36 52 56 0
      0 0 0 0
      pair_query0294.permutations pair_query2162.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0294 pair2162
        294 2162 100 2 8 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0294 pair_query2162
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 52 56 36
        81 2 9 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0320 ordered_query3788
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 56 52 36
        53 3 0 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0324 ordered_query3520
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 52 56 4
        53 3 4 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2464 ordered_query3756
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 56 52 4
        81 2 7 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2468 ordered_query3488
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0294_2267 :
    rowColumnCheck integerGrams directData pair0294 2267 = true := by
  apply row_decoded_column integerGrams directData pair0294 pair2267
    2267 pair_query2267.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0294 pair2267
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0294 pair2267
      4 36 62 66 0
      0 0 0 0
      pair_query0294.permutations pair_query2267.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0294 pair2267
        294 2267 100 2 8 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0294 pair_query2267
        holo_map100 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 62 66 36
        80 2 9 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0330 ordered_query4458
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0268 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 66 62 36
        52 3 0 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0334 ordered_query4190
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 62 66 4
        52 3 4 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2474 ordered_query4426
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 66 62 4
        80 2 7 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2478 ordered_query4158
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0214 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0295_0041 :
    rowColumnCheck integerGrams directData pair0295 41 = true := by
  apply row_decoded_column integerGrams directData pair0295 pair0041
    41 pair_query0041.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair0041
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0295 pair0041
      4 37 0 41 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query0295.permutations pair_query0041.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0295 pair0041
        295 41 5 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query0295 pair_query0041
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 41 37
        4 1 10 17 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query0268 ordered_query2784
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 0 37
        1 1 4 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query0309 ordered_query0037
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 0 41 4
        1 1 10 14 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query2479 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 41 0 4
        4 1 7 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query2520 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0280 (by decide +kernel))
  · exact scalar030_05

theorem coefficient_0295_0295 :
    rowColumnCheck integerGrams directData pair0295 295 = true := by
  apply row_decoded_column integerGrams directData pair0295 pair0295
    295 pair_query0295.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair0295
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0295 pair0295
      4 37 4 37 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query0295.permutations pair_query0295.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0295 pair0295
        295 295 5 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query0295 pair_query0295
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 37 37
        0 0 4 37 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0272 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 4 37
        5 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0305 ordered_query0305
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 4 37 4
        5 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query2483 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 4 4
        0 0 37 4 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query2516 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2483 (by decide +kernel))
  · exact scalar030_07

theorem coefficient_0295_0358 :
    rowColumnCheck integerGrams directData pair0295 358 = true := by
  apply row_decoded_column integerGrams directData pair0295 pair0358
    358 pair_query0358.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair0358
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0295 pair0358
      4 37 5 38 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0295.permutations pair_query0358.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0295 pair0358
        295 358 5 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0295 pair_query0358
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 38 37
        8 1 1 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query2583
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 38 5 37
        13 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0306 ordered_query0372
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 5 38 4
        13 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2484 ordered_query2550
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 38 5 4
        8 1 7 11 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2517 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0291 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0295_0420 :
    rowColumnCheck integerGrams directData pair0295 420 = true := by
  apply row_decoded_column integerGrams directData pair0295 pair0420
    420 pair_query0420.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair0420
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0295 pair0420
      4 37 6 39 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0295.permutations pair_query0420.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0295 pair0420
        295 420 5 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0295 pair_query0420
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 39 37
        136 1 1 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query2650
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 39 6 37
        141 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0307 ordered_query0439
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 6 39 4
        141 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2485 ordered_query2617
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 39 6 4
        136 1 7 11 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2518 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0291 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0295_0481 :
    rowColumnCheck integerGrams directData pair0295 481 = true := by
  apply row_decoded_column integerGrams directData pair0295 pair0481
    481 pair_query0481.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair0481
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0295 pair0481
      4 37 7 40 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0295.permutations pair_query0481.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0295 pair0481
        295 481 5 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0295 pair_query0481
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 40 37
        128 1 1 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query2717
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 40 7 37
        133 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0308 ordered_query0506
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 7 40 4
        133 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2486 ordered_query2684
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 40 7 4
        128 1 7 11 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2519 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0291 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0295_0543 :
    rowColumnCheck integerGrams directData pair0295 543 = true := by
  apply row_decoded_column integerGrams directData pair0295 pair0543
    543 pair_query0543.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair0543
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0295 pair0543
      4 37 8 43 0
      0 0 0 0
      pair_query0295.permutations pair_query0543.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0295 pair0543
        295 543 5 2 1 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0295 pair_query0543
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 43 37
        64 1 30 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0276 ordered_query2918
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1217 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 8 37
        69 2 8 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0311 ordered_query0573
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 8 43 4
        69 2 10 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2487 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 43 8 4
        64 1 7 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2522 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0300 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0295_0768 :
    rowColumnCheck integerGrams directData pair0295 768 = true := by
  apply row_decoded_column integerGrams directData pair0295 pair0768
    768 pair_query0768.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair0768
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0295 pair0768
      4 37 12 42 0
      0 0 0 0
      pair_query0295.permutations pair_query0768.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0295 pair0768
        295 768 5 2 1 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0295 pair_query0768
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 42 37
        68 1 20 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0280 ordered_query2851
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0817 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 42 12 37
        65 2 9 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0310 ordered_query0841
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 12 42 4
        65 2 10 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2491 ordered_query2818
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 42 12 4
        68 1 7 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2521 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0310 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0295_1174 :
    rowColumnCheck integerGrams directData pair0295 1174 = true := by
  apply row_decoded_column integerGrams directData pair0295 pair1174
    1174 pair_query1174.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair1174
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0295 pair1174
      4 37 20 44 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0295.permutations pair_query1174.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0295 pair1174
        295 1174 5 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0295 pair_query1174
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 44 37
        2 1 4 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query2985
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 44 20 37
        7 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0312 ordered_query1377
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 20 44 4
        7 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2499 ordered_query2952
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 44 20 4
        2 1 7 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2523 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0294 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0295_1476 :
    rowColumnCheck integerGrams directData pair0295 1476 = true := by
  apply row_decoded_column integerGrams directData pair0295 pair1476
    1476 pair_query1476.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair1476
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0295 pair1476
      4 37 27 45 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0295.permutations pair_query1476.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0295 pair1476
        295 1476 5 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0295 pair_query1476
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 45 37
        34 1 4 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query3052
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 45 27 37
        39 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0313 ordered_query1846
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 27 45 4
        39 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2506 ordered_query3019
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 45 27 4
        34 1 7 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2524 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0294 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0295_1729 :
    rowColumnCheck integerGrams directData pair0295 1729 = true := by
  apply row_decoded_column integerGrams directData pair0295 pair1729
    1729 pair_query1729.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair1729
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0295 pair1729
      4 37 34 46 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0295.permutations pair_query1729.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0295 pair1729
        295 1729 5 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0295 pair_query1729
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 46 37
        32 1 4 17 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query3119
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 46 34 37
        37 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0314 ordered_query2315
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 34 46 4
        37 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2513 ordered_query3086
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 46 34 4
        32 1 7 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2525 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0294 (by decide +kernel))
  · exact scalar063_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0295_2082 :
    rowColumnCheck integerGrams directData pair0295 2082 = true := by
  apply row_decoded_column integerGrams directData pair0295 pair2082
    2082 pair_query2082.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair2082
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0295 pair2082
      4 37 47 61 0
      0 0 0 0
      pair_query0295.permutations pair_query2082.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0295 pair2082
        295 2082 5 2 1 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0295 pair_query2082
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 61 37
        21 2 1 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0315 ordered_query4124
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 47 37
        16 1 4 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query3186
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 47 61 4
        16 1 30 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2526 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1214 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 61 47 4
        21 2 20 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2540 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0295_2148 :
    rowColumnCheck integerGrams directData pair0295 2148 = true := by
  apply row_decoded_column integerGrams directData pair0295 pair2148
    2148 pair_query2148.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair2148
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0295 pair2148
      4 37 51 57 0
      0 0 0 0
      pair_query0295.permutations pair_query2148.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0295 pair2148
        295 2148 5 2 1 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0295 pair_query2148
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 57 37
        17 1 4 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query3856
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 51 37
        20 2 1 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0325 ordered_query3454
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 51 57 4
        20 2 24 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2530 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0682 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 57 51 4
        17 1 20 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2536 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0814 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0295_2169 :
    rowColumnCheck integerGrams directData pair0295 2169 = true := by
  apply row_decoded_column integerGrams directData pair0295 pair2169
    2169 pair_query2169.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair2169
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0295 pair2169
      4 37 52 63 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0295.permutations pair_query2169.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0295 pair2169
        295 2169 5 2 1 12 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0295 pair_query2169
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 52 63 37
        81 2 9 25 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0320 ordered_query4258
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 63 52 37
        84 2 8 21 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0331 ordered_query3521
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 52 63 4
        84 2 24 19 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2531 ordered_query4225
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0691 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 63 52 4
        81 2 20 18 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query2542 ordered_query3488
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0578 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0295_2182 :
    rowColumnCheck integerGrams directData pair0295 2182 = true := by
  apply row_decoded_column integerGrams directData pair0295 pair2182
    2182 pair_query2182.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0295 pair2182
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0295 pair2182
      4 37 53 62 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0295.permutations pair_query2182.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0295 pair2182
        295 2182 5 2 1 13 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0295 pair_query2182
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 62 37
        85 2 8 25 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0321 ordered_query4191
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 62 53 37
        80 2 9 21 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0330 ordered_query3588
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 53 62 4
        80 2 24 18 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2532 ordered_query4158
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0690 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 62 53 4
        85 2 20 19 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query2541 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0296_0107 :
    rowColumnCheck integerGrams directData pair0296 107 = true := by
  apply row_decoded_column integerGrams directData pair0296 pair0107
    107 pair_query0107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair0107
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0296 pair0107
      4 38 1 41 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0296.permutations pair_query0107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0296 pair0107
        296 107 13 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0296 pair_query0107
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 1 41 38
        12 2 10 14 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0269 ordered_query2785
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 1 38
        1 1 4 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query0105
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 1 41 4
        1 1 11 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2547 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0454 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 41 1 4
        12 2 5 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2587 ordered_query0071
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0141 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0296_0296 :
    rowColumnCheck integerGrams directData pair0296 296 = true := by
  apply row_decoded_column integerGrams directData pair0296 pair0296
    296 pair_query0296.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair0296
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0296 pair0296
      4 38 4 38 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0296.permutations pair_query0296.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0296 pair0296
        296 296 13 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0296 pair_query0296
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 38 38
        0 0 4 38 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query2584
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 38 4 38
        13 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0306 ordered_query0306
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 4 38 4
        13 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2550 ordered_query2550
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 38 4 4
        0 0 38 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2584 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2550 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0296_0357 :
    rowColumnCheck integerGrams directData pair0296 357 = true := by
  apply row_decoded_column integerGrams directData pair0296 pair0357
    357 pair_query0357.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair0357
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0296 pair0357
      4 38 5 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0296.permutations pair_query0357.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0296 pair0357
        296 357 13 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0296 pair_query0357
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 37 38
        8 1 1 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query2517
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 5 38
        5 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0305 ordered_query0373
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 5 37 4
        5 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2551 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 37 5 4
        8 1 17 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2583 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0691 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0296_0421 :
    rowColumnCheck integerGrams directData pair0296 421 = true := by
  apply row_decoded_column integerGrams directData pair0296 pair0421
    421 pair_query0421.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair0421
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0296 pair0421
      4 38 6 40 0
      0 0 0 0
      pair_query0296.permutations pair_query0421.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0296 pair0421
        296 421 13 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0296 pair_query0421
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 40 38
        136 1 1 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query2718
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 40 6 38
        133 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0308 ordered_query0440
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 6 40 4
        133 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2552 ordered_query2684
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 40 6 4
        136 1 27 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2586 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1091 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0296_0480 :
    rowColumnCheck integerGrams directData pair0296 480 = true := by
  apply row_decoded_column integerGrams directData pair0296 pair0480
    480 pair_query0480.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair0480
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0296 pair0480
      4 38 7 39 0
      0 0 0 0
      pair_query0296.permutations pair_query0480.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0296 pair0480
        296 480 13 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0296 pair_query0480
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 39 38
        128 1 1 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query2651
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 39 7 38
        141 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0307 ordered_query0507
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 7 39 4
        141 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2553 ordered_query2617
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 39 7 4
        128 1 37 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2585 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1491 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0296_0601 :
    rowColumnCheck integerGrams directData pair0296 601 = true := by
  apply row_decoded_column integerGrams directData pair0296 pair0601
    601 pair_query0601.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair0601
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0296 pair0601
      4 38 9 43 0
      0 0 0 0
      pair_query0296.permutations pair_query0601.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0296 pair0601
        296 601 13 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0296 pair_query0601
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 9 43 38
        72 2 24 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0277 ordered_query2919
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0686 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 9 38
        69 2 8 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0311 ordered_query0641
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 9 43 4
        69 2 11 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2555 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 43 9 4
        72 2 5 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2589 ordered_query0607
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0161 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0296_0822 :
    rowColumnCheck integerGrams directData pair0296 822 = true := by
  apply row_decoded_column integerGrams directData pair0296 pair0822
    822 pair_query0822.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair0822
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0296 pair0822
      4 38 13 42 0
      0 0 0 0
      pair_query0296.permutations pair_query0822.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0296 pair0822
        296 822 13 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0296 pair_query0822
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 13 42 38
        76 2 20 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0281 ordered_query2852
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 42 13 38
        65 2 9 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0310 ordered_query0909
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 13 42 4
        65 2 11 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2559 ordered_query2818
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 42 13 4
        76 2 5 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2588 ordered_query0875
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0165 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0296_2101 :
    rowColumnCheck integerGrams directData pair0296 2101 = true := by
  apply row_decoded_column integerGrams directData pair0296 pair2101
    2101 pair_query2101.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair2101
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0296 pair2101
      4 38 48 61 0
      0 0 0 0
      pair_query0296.permutations pair_query2101.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0296 pair2101
        296 2101 13 3 1 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0296 pair_query2101
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 48 61 38
        29 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0316 ordered_query4125
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 48 38
        16 1 4 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query3254
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 48 61 4
        16 1 31 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2594 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 61 48 4
        29 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2607 ordered_query3220
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0296_2149 :
    rowColumnCheck integerGrams directData pair0296 2149 = true := by
  apply row_decoded_column integerGrams directData pair0296 pair2149
    2149 pair_query2149.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0296 pair2149
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0296 pair2149
      4 38 51 58 0
      0 0 0 0
      pair_query0296.permutations pair_query2149.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0296 pair2149
        296 2149 13 3 1 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0296 pair_query2149
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 58 38
        17 1 4 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query3924
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 58 51 38
        28 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0326 ordered_query3455
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 51 58 4
        28 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2597 ordered_query3890
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 58 51 4
        17 1 21 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2604 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0854 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0297_0172 :
    rowColumnCheck integerGrams directData pair0297 172 = true := by
  apply row_decoded_column integerGrams directData pair0297 pair0172
    172 pair_query0172.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0297 pair0172
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0297 pair0172
      4 39 2 41 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0297.permutations pair_query0172.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0297 pair0172
        297 172 141 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0297 pair_query0172
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 2 41 39
        140 2 10 14 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0270 ordered_query2786
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 2 39
        1 1 4 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query0173
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 2 41 4
        1 1 12 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2615 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 41 2 4
        140 2 5 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2654 ordered_query0138
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0141 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0297_0297 :
    rowColumnCheck integerGrams directData pair0297 297 = true := by
  apply row_decoded_column integerGrams directData pair0297 pair0297
    297 pair_query0297.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0297 pair0297
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0297 pair0297
      4 39 4 39 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0297.permutations pair_query0297.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0297 pair0297
        297 297 141 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0297 pair_query0297
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 39 39
        0 0 4 39 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 39 4 39
        141 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0307 ordered_query0307
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 4 39 4
        141 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2617 ordered_query2617
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 4 4
        0 0 39 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2652 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2617 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0297_0360 :
    rowColumnCheck integerGrams directData pair0297 360 = true := by
  apply row_decoded_column integerGrams directData pair0297 pair0360
    360 pair_query0360.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0297 pair0360
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0297 pair0360
      4 39 5 40 0
      0 0 0 0
      pair_query0297.permutations pair_query0360.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0297 pair0360
        297 360 141 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0297 pair_query0360
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 40 39
        8 1 1 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query2719
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 40 5 39
        133 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0308 ordered_query0374
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 5 40 4
        133 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2618 ordered_query2684
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 40 5 4
        8 1 27 11 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2653 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1091 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0297_0418 :
    rowColumnCheck integerGrams directData pair0297 418 = true := by
  apply row_decoded_column integerGrams directData pair0297 pair0418
    418 pair_query0418.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0297 pair0418
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0297 pair0418
      4 39 6 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0297.permutations pair_query0418.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0297 pair0418
        297 418 141 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0297 pair_query0418
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 37 39
        136 1 1 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query2518
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 6 39
        5 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0305 ordered_query0441
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 6 37 4
        5 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2619 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 37 6 4
        136 1 17 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2650 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0691 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0297_0479 :
    rowColumnCheck integerGrams directData pair0297 479 = true := by
  apply row_decoded_column integerGrams directData pair0297 pair0479
    479 pair_query0479.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0297 pair0479
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0297 pair0479
      4 39 7 38 0
      0 0 0 0
      pair_query0297.permutations pair_query0479.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0297 pair0479
        297 479 141 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0297 pair_query0479
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 38 39
        128 1 1 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query2585
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 38 7 39
        13 3 1 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0306 ordered_query0508
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 7 38 4
        13 3 9 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2620 ordered_query2550
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 38 7 4
        128 1 27 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2651 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1091 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0297_0658 :
    rowColumnCheck integerGrams directData pair0297 658 = true := by
  apply row_decoded_column integerGrams directData pair0297 pair0658
    658 pair_query0658.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0297 pair0658
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0297 pair0658
      4 39 10 43 0
      0 0 0 0
      pair_query0297.permutations pair_query0658.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0297 pair0658
        297 658 141 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0297 pair_query0658
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 10 43 39
        200 2 24 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0278 ordered_query2920
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0686 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 10 39
        69 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0311 ordered_query0709
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 10 43 4
        69 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2623 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 43 10 4
        200 2 5 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2656 ordered_query0674
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0161 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0297_0875 :
    rowColumnCheck integerGrams directData pair0297 875 = true := by
  apply row_decoded_column integerGrams directData pair0297 pair0875
    875 pair_query0875.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0297 pair0875
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0297 pair0875
      4 39 14 42 0
      0 0 0 0
      pair_query0297.permutations pair_query0875.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0297 pair0875
        297 875 141 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0297 pair_query0875
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 14 42 39
        204 2 20 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0282 ordered_query2853
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 42 14 39
        65 2 9 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0310 ordered_query0977
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 14 42 4
        65 2 12 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2627 ordered_query2818
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 42 14 4
        204 2 5 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2655 ordered_query0942
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0165 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0297_2119 :
    rowColumnCheck integerGrams directData pair0297 2119 = true := by
  apply row_decoded_column integerGrams directData pair0297 pair2119
    2119 pair_query2119.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0297 pair2119
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0297 pair2119
      4 39 49 61 0
      0 0 0 0
      pair_query0297.permutations pair_query2119.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0297 pair2119
        297 2119 141 3 1 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0297 pair_query2119
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 49 61 39
        157 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0317 ordered_query4126
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 49 39
        16 1 4 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query3322
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 49 61 4
        16 1 32 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2662 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 61 49 4
        157 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2674 ordered_query3287
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0297_2150 :
    rowColumnCheck integerGrams directData pair0297 2150 = true := by
  apply row_decoded_column integerGrams directData pair0297 pair2150
    2150 pair_query2150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0297 pair2150
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0297 pair2150
      4 39 51 59 0
      0 0 0 0
      pair_query0297.permutations pair_query2150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0297 pair2150
        297 2150 141 3 1 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0297 pair_query2150
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 59 39
        17 1 4 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query3992
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 59 51 39
        156 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0327 ordered_query3456
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 51 59 4
        156 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2664 ordered_query3957
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 59 51 4
        17 1 22 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2672 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0894 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0298_0236 :
    rowColumnCheck integerGrams directData pair0298 236 = true := by
  apply row_decoded_column integerGrams directData pair0298 pair0236
    236 pair_query0236.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0298 pair0236
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0298 pair0236
      4 40 3 41 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0298.permutations pair_query0236.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0298 pair0236
        298 236 133 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0298 pair_query0236
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 3 41 40
        132 2 10 14 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0271 ordered_query2787
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 3 40
        1 1 4 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query0241
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 3 41 4
        1 1 13 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2683 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 41 3 4
        132 2 5 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2721 ordered_query0205
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0141 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0298_0298 :
    rowColumnCheck integerGrams directData pair0298 298 = true := by
  apply row_decoded_column integerGrams directData pair0298 pair0298
    298 pair_query0298.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0298 pair0298
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0298 pair0298
      4 40 4 40 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0298.permutations pair_query0298.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0298 pair0298
        298 298 133 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0298 pair_query0298
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 40 40
        0 0 4 40 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query2720
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 40 4 40
        133 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0308 ordered_query0308
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 4 40 4
        133 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2684 ordered_query2684
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 40 4 4
        0 0 40 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2720 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2684 (by decide +kernel))
  · exact scalar030_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0298_0359 :
    rowColumnCheck integerGrams directData pair0298 359 = true := by
  apply row_decoded_column integerGrams directData pair0298 pair0359
    359 pair_query0359.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0298 pair0359
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0298 pair0359
      4 40 5 39 0
      0 0 0 0
      pair_query0298.permutations pair_query0359.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0298 pair0359
        298 359 133 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0298 pair_query0359
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 39 40
        8 1 1 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query2653
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 39 5 40
        141 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0307 ordered_query0375
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 5 39 4
        141 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2685 ordered_query2617
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 39 5 4
        8 1 37 11 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2719 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1491 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0298_0419 :
    rowColumnCheck integerGrams directData pair0298 419 = true := by
  apply row_decoded_column integerGrams directData pair0298 pair0419
    419 pair_query0419.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0298 pair0419
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0298 pair0419
      4 40 6 38 0
      0 0 0 0
      pair_query0298.permutations pair_query0419.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0298 pair0419
        298 419 133 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0298 pair_query0419
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 38 40
        136 1 1 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query2586
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 38 6 40
        13 3 1 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0306 ordered_query0442
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 6 38 4
        13 3 10 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2686 ordered_query2550
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 38 6 4
        136 1 37 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2718 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1491 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0298_0478 :
    rowColumnCheck integerGrams directData pair0298 478 = true := by
  apply row_decoded_column integerGrams directData pair0298 pair0478
    478 pair_query0478.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0298 pair0478
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0298 pair0478
      4 40 7 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0298.permutations pair_query0478.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0298 pair0478
        298 478 133 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0298 pair_query0478
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 37 40
        128 1 1 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query2519
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 7 40
        5 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0305 ordered_query0509
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 7 37 4
        5 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2687 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 37 7 4
        128 1 17 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2717 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0691 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0298_0714 :
    rowColumnCheck integerGrams directData pair0298 714 = true := by
  apply row_decoded_column integerGrams directData pair0298 pair0714
    714 pair_query0714.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0298 pair0714
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0298 pair0714
      4 40 11 43 0
      0 0 0 0
      pair_query0298.permutations pair_query0714.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0298 pair0714
        298 714 133 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0298 pair_query0714
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 11 43 40
        192 2 24 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0279 ordered_query2921
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0686 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 11 40
        69 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0311 ordered_query0777
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 11 43 4
        69 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2691 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 43 11 4
        192 2 5 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2723 ordered_query0741
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0161 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0298_0927 :
    rowColumnCheck integerGrams directData pair0298 927 = true := by
  apply row_decoded_column integerGrams directData pair0298 pair0927
    927 pair_query0927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0298 pair0927
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0298 pair0927
      4 40 15 42 0
      0 0 0 0
      pair_query0298.permutations pair_query0927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0298 pair0927
        298 927 133 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0298 pair_query0927
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 15 42 40
        196 2 20 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0283 ordered_query2854
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 42 15 40
        65 2 9 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0310 ordered_query1045
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 15 42 4
        65 2 13 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2695 ordered_query2818
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 42 15 4
        196 2 5 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2722 ordered_query1009
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0165 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0298_2136 :
    rowColumnCheck integerGrams directData pair0298 2136 = true := by
  apply row_decoded_column integerGrams directData pair0298 pair2136
    2136 pair_query2136.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0298 pair2136
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0298 pair2136
      4 40 50 61 0
      0 0 0 0
      pair_query0298.permutations pair_query2136.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0298 pair2136
        298 2136 133 3 1 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0298 pair_query2136
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 50 61 40
        149 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0318 ordered_query4127
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 50 40
        16 1 4 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query3390
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 50 61 4
        16 1 33 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2730 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1334 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 61 50 4
        149 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2741 ordered_query3354
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0298_2151 :
    rowColumnCheck integerGrams directData pair0298 2151 = true := by
  apply row_decoded_column integerGrams directData pair0298 pair2151
    2151 pair_query2151.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0298 pair2151
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0298 pair2151
      4 40 51 60 0
      0 0 0 0
      pair_query0298.permutations pair_query2151.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0298 pair2151
        298 2151 133 3 1 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0298 pair_query2151
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 60 40
        17 1 4 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query4060
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 60 51 40
        148 3 1 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0328 ordered_query3457
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 51 60 4
        148 3 16 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2731 ordered_query4024
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 60 51 4
        17 1 23 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2740 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0934 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0299_0037 :
    rowColumnCheck integerGrams directData pair0299 37 = true := by
  apply row_decoded_column integerGrams directData pair0299 pair0037
    37 pair_query0037.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair0037
    23865452385123749400000000000 0 4
    ((-4375064988034342296894599400) + ((-35964312992178502628690843850) + ((-9808475202645393100055769540) + ((-9808475202645393100055769540) + (-35505481154991366474303017670)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0299 pair0037
      4 41 0 37 (-4375064988034342296894599400)
      (-35964312992178502628690843850) (-9808475202645393100055769540) (-9808475202645393100055769540) (-35505481154991366474303017670)
      pair_query0299.permutations pair_query0037.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0299 pair0037
        299 37 1 1 4 0 20
        1 1 (-4375064988034342296894599400) (-4375064988034342296894599400)
        _ _ IntegerQuarticData.holo1 pair_query0299 pair_query0037
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 37 41
        4 1 10 7 40
        1 1 (-35964312992178502628690843850) (-35964312992178502628690843850) IntegerQuarticData.mixed1
        ordered_query0268 ordered_query2520
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 0 41
        5 2 1 0 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query0305 ordered_query0041
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 0 37 4
        5 2 17 10 28
        1 1 (-9808475202645393100055769540) (-9808475202645393100055769540) IntegerQuarticData.mixed2
        ordered_query2747 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 37 0 4
        4 1 17 0 40
        1 1 (-35505481154991366474303017670) (-35505481154991366474303017670) IntegerQuarticData.mixed1
        ordered_query2784 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0680 (by decide +kernel))
  · exact scalar057_05

theorem coefficient_0299_0104 :
    rowColumnCheck integerGrams directData pair0299 104 = true := by
  apply row_decoded_column integerGrams directData pair0299 pair0104
    104 pair_query0104.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair0104
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0299 pair0104
      4 41 1 38 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0299.permutations pair_query0104.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0299 pair0104
        299 104 1 1 4 1 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0299 pair_query0104
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 1 38 41
        12 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0269 ordered_query2587
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 38 1 41
        13 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0306 ordered_query0108
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 1 38 4
        13 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2748 ordered_query2550
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 38 1 4
        12 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2785 ordered_query0071
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0299_0170 :
    rowColumnCheck integerGrams directData pair0299 170 = true := by
  apply row_decoded_column integerGrams directData pair0299 pair0170
    170 pair_query0170.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair0170
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0299 pair0170
      4 41 2 39 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0299.permutations pair_query0170.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0299 pair0170
        299 170 1 1 4 2 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0299 pair_query0170
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 2 39 41
        140 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0270 ordered_query2654
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 39 2 41
        141 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0307 ordered_query0175
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 2 39 4
        141 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2749 ordered_query2617
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 39 2 4
        140 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2786 ordered_query0138
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0299_0235 :
    rowColumnCheck integerGrams directData pair0299 235 = true := by
  apply row_decoded_column integerGrams directData pair0299 pair0235
    235 pair_query0235.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair0235
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0299 pair0235
      4 41 3 40 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0299.permutations pair_query0235.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0299 pair0235
        299 235 1 1 4 3 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0299 pair_query0235
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 3 40 41
        132 2 10 5 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0271 ordered_query2721
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 40 3 41
        133 3 1 0 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0308 ordered_query0242
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 3 40 4
        133 3 11 8 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2750 ordered_query2684
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0206 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 40 3 4
        132 2 14 1 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2787 ordered_query0205
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0393 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0299_0299 :
    rowColumnCheck integerGrams directData pair0299 299 = true := by
  apply row_decoded_column integerGrams directData pair0299 pair0299
    299 pair_query0299.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair0299
    23865452385123749400000000000 16 4
    (216693743492077617554804555540 + ((-26945314509659105560141661520) + (62385619911942009448341075500 + (61196694236783576917137692000 + (-26945314509659105560141661520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0299 pair0299
      4 41 4 41 216693743492077617554804555540
      (-26945314509659105560141661520) 62385619911942009448341075500 61196694236783576917137692000 (-26945314509659105560141661520)
      pair_query0299.permutations pair_query0299.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0299 pair0299
        299 299 1 1 4 4 20
        1 1 216693743492077617554804555540 216693743492077617554804555540
        _ _ IntegerQuarticData.holo1 pair_query0299 pair_query0299
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 41 41
        0 0 4 41 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query2788
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 4 41
        1 1 4 4 40
        1 1 62385619911942009448341075500 62385619911942009448341075500 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query0309
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 4 41 4
        1 1 14 14 40
        1 1 61196694236783576917137692000 61196694236783576917137692000 IntegerQuarticData.mixed1
        ordered_query2751 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 41 4 4
        0 0 41 4 67
        1 1 (-26945314509659105560141661520) (-26945314509659105560141661520) IntegerQuarticData.mixed0
        ordered_query2788 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2751 (by decide +kernel))
  · exact scalar057_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0299_0542 :
    rowColumnCheck integerGrams directData pair0299 542 = true := by
  apply row_decoded_column integerGrams directData pair0299 pair0542
    542 pair_query0542.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair0542
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0299 pair0542
      4 41 8 42 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0299.permutations pair_query0542.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0299 pair0542
        299 542 1 1 4 5 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0299 pair_query0542
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 42 41
        64 1 30 27 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0276 ordered_query2855
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 42 8 41
        65 2 9 8 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0310 ordered_query0577
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 8 42 4
        65 2 19 18 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query2755 ordered_query2818
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0550 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 42 8 4
        64 1 37 20 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2789 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1500 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0299_0769 :
    rowColumnCheck integerGrams directData pair0299 769 = true := by
  apply row_decoded_column integerGrams directData pair0299 pair0769
    769 pair_query0769.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair0769
    23865452385123749400000000000 0 (-4)
    (211145684620858219051584194430 + ((-15069161286069250453264301130) + ((-42771680512415268729187132260) + ((-42773871995809451815868459910) + (-15069161286069250453264301130)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0299 pair0769
      4 41 12 43 211145684620858219051584194430
      (-15069161286069250453264301130) (-42771680512415268729187132260) (-42773871995809451815868459910) (-15069161286069250453264301130)
      pair_query0299.permutations pair_query0769.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0299 pair0769
        299 769 1 1 4 6 20
        1 1 211145684620858219051584194430 211145684620858219051584194430
        _ _ IntegerQuarticData.holo1 pair_query0299 pair_query0769
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 43 41
        68 1 20 37 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query0280 ordered_query2922
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0837 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 12 41
        69 2 8 9 28
        (-1) (-1) (-42771680512415268729187132260) (-42771680512415268729187132260) IntegerQuarticData.mixed2
        ordered_query0311 ordered_query0845
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 12 43 4
        69 2 18 19 28
        (-1) (-1) (-42773871995809451815868459910) (-42773871995809451815868459910) IntegerQuarticData.mixed2
        ordered_query2759 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0523 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 43 12 4
        68 1 27 30 40
        (-1) (-1) (-15069161286069250453264301130) (-15069161286069250453264301130) IntegerQuarticData.mixed1
        ordered_query2790 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1110 (by decide +kernel))
  · exact scalar057_01

theorem coefficient_0299_0980 :
    rowColumnCheck integerGrams directData pair0299 980 = true := by
  apply row_decoded_column integerGrams directData pair0299 pair0980
    980 pair_query0980.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair0980
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0299 pair0980
      4 41 16 44 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0299.permutations pair_query0980.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0299 pair0980
        299 980 1 1 4 7 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0299 pair_query0980
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 16 44 41
        6 2 1 14 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0284 ordered_query2989
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 44 16 41
        7 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0312 ordered_query1113
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 16 44 4
        7 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2763 ordered_query2952
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 44 16 4
        6 2 5 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2791 ordered_query1076
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0150 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0299_1310 :
    rowColumnCheck integerGrams directData pair0299 1310 = true := by
  apply row_decoded_column integerGrams directData pair0299 pair1310
    1310 pair_query1310.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair1310
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0299 pair1310
      4 41 23 45 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0299.permutations pair_query1310.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0299 pair1310
        299 1310 1 1 4 8 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0299 pair_query1310
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 45 41
        38 2 1 14 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0291 ordered_query3056
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 45 23 41
        39 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0313 ordered_query1582
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 23 45 4
        39 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2770 ordered_query3019
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 45 23 4
        38 2 5 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2792 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0150 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0299_1591 :
    rowColumnCheck integerGrams directData pair0299 1591 = true := by
  apply row_decoded_column integerGrams directData pair0299 pair1591
    1591 pair_query1591.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair1591
    23865452385123749400000000000 0 4
    ((-103216738485707153712623738520) + (3321887894432609402906495490 + (553674859541233024508203290 + (557478296805704282302544250 + 3321887894432609402906495490))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0299 pair1591
      4 41 30 46 (-103216738485707153712623738520)
      3321887894432609402906495490 553674859541233024508203290 557478296805704282302544250 3321887894432609402906495490
      pair_query0299.permutations pair_query1591.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0299 pair1591
        299 1591 1 1 4 9 20
        1 1 (-103216738485707153712623738520) (-103216738485707153712623738520)
        _ _ IntegerQuarticData.holo1 pair_query0299 pair_query1591
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 30 46 41
        36 2 1 14 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query0298 ordered_query3123
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 46 30 41
        37 3 0 1 18
        1 1 553674859541233024508203290 553674859541233024508203290 IntegerQuarticData.mixed3
        ordered_query0314 ordered_query2051
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 30 46 4
        37 3 8 11 18
        1 1 557478296805704282302544250 557478296805704282302544250 IntegerQuarticData.mixed3
        ordered_query2777 ordered_query3086
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 46 30 4
        36 2 5 10 28
        1 1 3321887894432609402906495490 3321887894432609402906495490 IntegerQuarticData.mixed2
        ordered_query2793 ordered_query2014
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0150 (by decide +kernel))
  · exact scalar057_04

theorem coefficient_0299_2078 :
    rowColumnCheck integerGrams directData pair0299 2078 = true := by
  apply row_decoded_column integerGrams directData pair0299 pair2078
    2078 pair_query2078.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair2078
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0299 pair2078
      4 41 47 57 0
      0 0 0 0
      pair_query0299.permutations pair_query2078.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0299 pair2078
        299 2078 1 1 4 10 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0299 pair_query2078
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 57 41
        21 2 1 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0315 ordered_query3860
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 47 41
        20 2 1 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0325 ordered_query3190
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 47 57 4
        20 2 25 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2794 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0710 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 57 47 4
        21 2 21 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2804 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0598 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0299_2098 :
    rowColumnCheck integerGrams directData pair0299 2098 = true := by
  apply row_decoded_column integerGrams directData pair0299 pair2098
    2098 pair_query2098.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair2098
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0299 pair2098
      4 41 48 58 0
      0 0 0 0
      pair_query0299.permutations pair_query2098.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0299 pair2098
        299 2098 1 1 4 11 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0299 pair_query2098
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 48 58 41
        29 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0316 ordered_query3927
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 58 48 41
        28 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0326 ordered_query3257
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 48 58 4
        28 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2795 ordered_query3890
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 58 48 4
        29 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2805 ordered_query3220
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0299_2117 :
    rowColumnCheck integerGrams directData pair0299 2117 = true := by
  apply row_decoded_column integerGrams directData pair0299 pair2117
    2117 pair_query2117.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair2117
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0299 pair2117
      4 41 49 59 0
      0 0 0 0
      pair_query0299.permutations pair_query2117.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0299 pair2117
        299 2117 1 1 4 12 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0299 pair_query2117
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 49 59 41
        157 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0317 ordered_query3994
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 59 49 41
        156 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0327 ordered_query3324
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 49 59 4
        156 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2796 ordered_query3957
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 59 49 4
        157 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2806 ordered_query3287
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0299_2135 :
    rowColumnCheck integerGrams directData pair0299 2135 = true := by
  apply row_decoded_column integerGrams directData pair0299 pair2135
    2135 pair_query2135.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair2135
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0299 pair2135
      4 41 50 60 0
      0 0 0 0
      pair_query0299.permutations pair_query2135.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0299 pair2135
        299 2135 1 1 4 13 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0299 pair_query2135
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 50 60 41
        149 3 1 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0318 ordered_query4061
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 60 50 41
        148 3 1 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0328 ordered_query3391
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 50 60 4
        148 3 17 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2797 ordered_query4024
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 60 50 4
        149 3 15 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2807 ordered_query3354
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0278 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0299_2152 :
    rowColumnCheck integerGrams directData pair0299 2152 = true := by
  apply row_decoded_column integerGrams directData pair0299 pair2152
    2152 pair_query2152.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair2152
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0299 pair2152
      4 41 51 61 0
      0 0 0 0
      pair_query0299.permutations pair_query2152.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0299 pair2152
        299 2152 1 1 4 14 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0299 pair_query2152
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 61 41
        17 1 4 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query4128
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 51 41
        16 1 4 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query3458
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 51 61 4
        16 1 34 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2798 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 61 51 4
        17 1 24 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2808 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0974 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0299_2168 :
    rowColumnCheck integerGrams directData pair0299 2168 = true := by
  apply row_decoded_column integerGrams directData pair0299 pair2168
    2168 pair_query2168.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair2168
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0299 pair2168
      4 41 52 62 0
      0 0 0 0
      pair_query0299.permutations pair_query2168.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0299 pair2168
        299 2168 1 1 4 15 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0299 pair_query2168
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 52 62 41
        81 2 9 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0320 ordered_query4195
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0278 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 62 52 41
        80 2 9 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0330 ordered_query3525
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 52 62 4
        80 2 27 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2799 ordered_query4158
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0774 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 62 52 4
        81 2 23 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2809 ordered_query3488
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0662 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0299_2183 :
    rowColumnCheck integerGrams directData pair0299 2183 = true := by
  apply row_decoded_column integerGrams directData pair0299 pair2183
    2183 pair_query2183.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair2183
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0299 pair2183
      4 41 53 63 0
      0 0 0 0
      pair_query0299.permutations pair_query2183.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0299 pair2183
        299 2183 1 1 4 16 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0299 pair_query2183
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 63 41
        85 2 8 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0321 ordered_query4262
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 63 53 41
        84 2 8 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0331 ordered_query3592
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 53 63 4
        84 2 26 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2800 ordered_query4225
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0747 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 63 53 4
        85 2 22 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2810 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0635 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0299_2197 :
    rowColumnCheck integerGrams directData pair0299 2197 = true := by
  apply row_decoded_column integerGrams directData pair0299 pair2197
    2197 pair_query2197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair2197
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0299 pair2197
      4 41 54 64 0
      0 0 0 0
      pair_query0299.permutations pair_query2197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0299 pair2197
        299 2197 1 1 4 17 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0299 pair_query2197
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 54 64 41
        23 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0322 ordered_query4329
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 64 54 41
        22 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0332 ordered_query3659
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 54 64 4
        22 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2801 ordered_query4292
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 64 54 4
        23 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2811 ordered_query3622
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0299_2210 :
    rowColumnCheck integerGrams directData pair0299 2210 = true := by
  apply row_decoded_column integerGrams directData pair0299 pair2210
    2210 pair_query2210.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair2210
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0299 pair2210
      4 41 55 65 0
      0 0 0 0
      pair_query0299.permutations pair_query2210.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0299 pair2210
        299 2210 1 1 4 18 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0299 pair_query2210
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 55 65 41
        55 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0323 ordered_query4396
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 65 55 41
        54 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0333 ordered_query3726
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 55 65 4
        54 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2802 ordered_query4359
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 65 55 4
        55 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2812 ordered_query3689
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0299_2222 :
    rowColumnCheck integerGrams directData pair0299 2222 = true := by
  apply row_decoded_column integerGrams directData pair0299 pair2222
    2222 pair_query2222.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0299 pair2222
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0299 pair2222
      4 41 56 66 0
      0 0 0 0
      pair_query0299.permutations pair_query2222.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0299 pair2222
        299 2222 1 1 4 19 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0299 pair_query2222
        holo_map001 holo_dim1 holo_nums1
        entry_holo1_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 56 66 41
        53 3 0 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0324 ordered_query4463
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 66 56 41
        52 3 0 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0334 ordered_query3793
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 56 66 4
        52 3 16 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2803 ordered_query4426
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 66 56 4
        53 3 14 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2813 ordered_query3756
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0300_0043 :
    rowColumnCheck integerGrams directData pair0300 43 = true := by
  apply row_decoded_column integerGrams directData pair0300 pair0043
    43 pair_query0043.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair0043
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0300 pair0043
      4 42 0 43 0
      0 0 0 0
      pair_query0300.permutations pair_query0043.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0300 pair0043
        300 43 65 2 9 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0300 pair_query0043
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0126 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 43 42
        4 1 10 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0268 ordered_query2923
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0437 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 0 42
        69 2 8 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0311 ordered_query0042
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 0 43 4
        69 2 17 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2814 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 43 0 4
        4 1 27 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2857 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1080 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0300_0300 :
    rowColumnCheck integerGrams directData pair0300 300 = true := by
  apply row_decoded_column integerGrams directData pair0300 pair0300
    300 pair_query0300.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair0300
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0300 pair0300
      4 42 4 42 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0300.permutations pair_query0300.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0300 pair0300
        300 300 65 2 9 9 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0300 pair_query0300
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 42 42
        0 0 4 42 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query2856
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 42 4 42
        65 2 9 9 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0310 ordered_query0310
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 4 42 4
        65 2 18 18 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query2818 ordered_query2818
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0522 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 42 4 4
        0 0 42 4 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2856 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2818 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0300_0541 :
    rowColumnCheck integerGrams directData pair0300 541 = true := by
  apply row_decoded_column integerGrams directData pair0300 pair0541
    541 pair_query0541.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair0541
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0300 pair0541
      4 42 8 41 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0300.permutations pair_query0541.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0300 pair0541
        300 541 65 2 9 8 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0300 pair_query0541
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 41 42
        64 1 30 37 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0276 ordered_query2789
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 8 42
        1 1 4 5 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query0578
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 8 41 4
        1 1 15 14 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query2822 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 41 8 4
        64 1 27 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2855 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1100 (by decide +kernel))
  · exact scalar030_02

theorem coefficient_0300_0763 :
    rowColumnCheck integerGrams directData pair0300 763 = true := by
  apply row_decoded_column integerGrams directData pair0300 pair0763
    763 pair_query0763.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair0763
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0300 pair0763
      4 42 12 37 0
      0 0 0 0
      pair_query0300.permutations pair_query0763.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0300 pair0763
        300 763 65 2 9 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0300 pair_query0763
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0127 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 37 42
        68 1 20 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0280 ordered_query2521
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0807 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 12 42
        5 2 1 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0305 ordered_query0846
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 12 37 4
        5 2 18 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2826 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 37 12 4
        68 1 17 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2851 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0710 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0300_0818 :
    rowColumnCheck integerGrams directData pair0300 818 = true := by
  apply row_decoded_column integerGrams directData pair0300 pair0818
    818 pair_query0818.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair0818
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0300 pair0818
      4 42 13 38 0
      0 0 0 0
      pair_query0300.permutations pair_query0818.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0300 pair0818
        300 818 65 2 9 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0300 pair_query0818
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0128 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 13 38 42
        76 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0281 ordered_query2588
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 38 13 42
        13 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0306 ordered_query0913
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 13 38 4
        13 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2827 ordered_query2550
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 38 13 4
        76 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2852 ordered_query0875
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0300_0872 :
    rowColumnCheck integerGrams directData pair0300 872 = true := by
  apply row_decoded_column integerGrams directData pair0300 pair0872
    872 pair_query0872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair0872
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0300 pair0872
      4 42 14 39 0
      0 0 0 0
      pair_query0300.permutations pair_query0872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0300 pair0872
        300 872 65 2 9 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0300 pair_query0872
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0129 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 14 39 42
        204 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0282 ordered_query2655
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 39 14 42
        141 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0307 ordered_query0980
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 14 39 4
        141 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2828 ordered_query2617
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 39 14 4
        204 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2853 ordered_query0942
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0300_0925 :
    rowColumnCheck integerGrams directData pair0300 925 = true := by
  apply row_decoded_column integerGrams directData pair0300 pair0925
    925 pair_query0925.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair0925
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0300 pair0925
      4 42 15 40 0
      0 0 0 0
      pair_query0300.permutations pair_query0925.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0300 pair0925
        300 925 65 2 9 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0300 pair_query0925
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0130 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 15 40 42
        196 2 20 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0283 ordered_query2722
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0565 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 40 15 42
        133 3 1 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0308 ordered_query1047
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 15 40 4
        133 3 12 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2829 ordered_query2684
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 40 15 4
        196 2 14 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2854 ordered_query1009
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0417 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0300_1265 :
    rowColumnCheck integerGrams directData pair0300 1265 = true := by
  apply row_decoded_column integerGrams directData pair0300 pair1265
    1265 pair_query1265.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair1265
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0300 pair1265
      4 42 22 44 0
      0 0 0 0
      pair_query0300.permutations pair_query1265.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0300 pair1265
        300 1265 65 2 9 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0300 pair_query1265
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0131 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 22 44 42
        70 2 8 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0290 ordered_query2990
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 44 22 42
        7 3 0 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0312 ordered_query1516
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 22 44 4
        7 3 9 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2836 ordered_query2952
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 44 22 4
        70 2 5 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2858 ordered_query1478
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0300_1553 :
    rowColumnCheck integerGrams directData pair0300 1553 = true := by
  apply row_decoded_column integerGrams directData pair0300 pair1553
    1553 pair_query1553.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair1553
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0300 pair1553
      4 42 29 45 0
      0 0 0 0
      pair_query0300.permutations pair_query1553.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0300 pair1553
        300 1553 65 2 9 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0300 pair_query1553
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0132 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 45 42
        102 2 8 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0297 ordered_query3057
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 45 29 42
        39 3 0 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0313 ordered_query1985
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 29 45 4
        39 3 9 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2843 ordered_query3019
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 45 29 4
        102 2 5 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2859 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0300_1792 :
    rowColumnCheck integerGrams directData pair0300 1792 = true := by
  apply row_decoded_column integerGrams directData pair0300 pair1792
    1792 pair_query1792.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair1792
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0300 pair1792
      4 42 36 46 0
      0 0 0 0
      pair_query0300.permutations pair_query1792.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0300 pair1792
        300 1792 65 2 9 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0300 pair_query1792
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 36 46 42
        100 2 8 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0304 ordered_query3124
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 46 36 42
        37 3 0 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0314 ordered_query2454
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 36 46 4
        37 3 9 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2850 ordered_query3086
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 46 36 4
        100 2 5 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2860 ordered_query2416
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0159 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0300_2084 :
    rowColumnCheck integerGrams directData pair0300 2084 = true := by
  apply row_decoded_column integerGrams directData pair0300 pair2084
    2084 pair_query2084.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair2084
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (8754044484232528676503037730 + (34243527198477718498674462165 + (34242231940427512342629963675 + 8754044484232528676503037730))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0300 pair2084
      4 42 47 63 (-181455657647865285794310501300)
      8754044484232528676503037730 34243527198477718498674462165 34242231940427512342629963675 8754044484232528676503037730
      pair_query0300.permutations pair_query2084.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0300 pair2084
        300 2084 65 2 9 10 14
        (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0300 pair_query2084
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 63 42
        21 2 1 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0315 ordered_query4263
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 63 47 42
        84 2 8 20 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0331 ordered_query3191
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 47 63 4
        84 2 25 19 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query2861 ordered_query4225
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0719 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 63 47 4
        21 2 22 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2877 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0626 (by decide +kernel))
  · exact scalar047_01

theorem coefficient_0300_2153 :
    rowColumnCheck integerGrams directData pair0300 2153 = true := by
  apply row_decoded_column integerGrams directData pair0300 pair2153
    2153 pair_query2153.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair2153
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0300 pair2153
      4 42 51 62 0
      0 0 0 0
      pair_query0300.permutations pair_query2153.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0300 pair2153
        300 2153 65 2 9 13 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0300 pair_query2153
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 62 42
        17 1 4 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query4196
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 62 51 42
        80 2 9 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0330 ordered_query3459
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 51 62 4
        80 2 26 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2865 ordered_query4158
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0746 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 62 51 4
        17 1 25 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2876 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1014 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0300_2167 :
    rowColumnCheck integerGrams directData pair0300 2167 = true := by
  apply row_decoded_column integerGrams directData pair0300 pair2167
    2167 pair_query2167.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair2167
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0300 pair2167
      4 42 52 61 0
      0 0 0 0
      pair_query0300.permutations pair_query2167.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0300 pair2167
        300 2167 65 2 9 12 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0300 pair_query2167
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 52 61 42
        81 2 9 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0320 ordered_query4129
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0279 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 52 42
        16 1 4 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query3526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 52 61 4
        16 1 35 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2866 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 61 52 4
        81 2 22 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2875 ordered_query3488
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0634 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0300_2177 :
    rowColumnCheck integerGrams directData pair0300 2177 = true := by
  apply row_decoded_column integerGrams directData pair0300 pair2177
    2177 pair_query2177.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0300 pair2177
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34243527198477718498674462165) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34242231940427512342629963675)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0300 pair2177
      4 42 53 57 181455657647865285794310501300
      (-34243527198477718498674462165) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34242231940427512342629963675)
      pair_query0300.permutations pair_query2177.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0300 pair2177
        300 2177 65 2 9 11 14
        (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0300 pair_query2177
        holo_map065 holo_dim2 holo_nums2
        entry_holo2_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 57 42
        85 2 8 24 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0321 ordered_query3861
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 53 42
        20 2 1 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0325 ordered_query3593
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 53 57 4
        20 2 26 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2867 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0738 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 57 53 4
        85 2 21 19 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query2871 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0607 (by decide +kernel))
  · exact scalar030_00

theorem coefficient_0301_0042 :
    rowColumnCheck integerGrams directData pair0301 42 = true := by
  apply row_decoded_column integerGrams directData pair0301 pair0042
    42 pair_query0042.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair0042
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0301 pair0042
      4 43 0 42 0
      0 0 0 0
      pair_query0301.permutations pair_query0042.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0301 pair0042
        301 42 69 2 8 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0301 pair_query0042
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 42 43
        4 1 10 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0268 ordered_query2857
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 42 0 43
        65 2 9 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0310 ordered_query0043
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 0 42 4
        65 2 17 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2881 ordered_query2818
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 42 0 4
        4 1 37 0 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2923 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1480 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0301_0301 :
    rowColumnCheck integerGrams directData pair0301 301 = true := by
  apply row_decoded_column integerGrams directData pair0301 pair0301
    301 pair_query0301.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair0301
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63739462047788371925818057320 + (63741653052967504025033587965 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0301 pair0301
      4 43 4 43 189990869593946265238772052675
      (-15543278036608574194811848980) 63739462047788371925818057320 63741653052967504025033587965 (-15543278036608574194811848980)
      pair_query0301.permutations pair_query0301.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0301 pair0301
        301 301 69 2 8 8 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0301 pair_query0301
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0120 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 43 43
        0 0 4 43 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query2924
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 4 43
        69 2 8 8 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0311 ordered_query0311
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 4 43 4
        69 2 19 19 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query2885 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 43 4 4
        0 0 43 4 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query2924 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2885 (by decide +kernel))
  · exact scalar047_03

theorem coefficient_0301_0537 :
    rowColumnCheck integerGrams directData pair0301 537 = true := by
  apply row_decoded_column integerGrams directData pair0301 pair0537
    537 pair_query0537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair0537
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0301 pair0537
      4 43 8 37 0
      0 0 0 0
      pair_query0301.permutations pair_query0537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0301 pair0537
        301 537 69 2 8 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0301 pair_query0537
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 37 43
        64 1 30 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0276 ordered_query2522
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 8 43
        5 2 1 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0305 ordered_query0579
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 8 37 4
        5 2 19 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2889 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 37 8 4
        64 1 17 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2918 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0700 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0301_0596 :
    rowColumnCheck integerGrams directData pair0301 596 = true := by
  apply row_decoded_column integerGrams directData pair0301 pair0596
    596 pair_query0596.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair0596
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0301 pair0596
      4 43 9 38 0
      0 0 0 0
      pair_query0301.permutations pair_query0596.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0301 pair0596
        301 596 69 2 8 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0301 pair_query0596
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 9 38 43
        72 2 24 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0277 ordered_query2589
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 38 9 43
        13 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0306 ordered_query0646
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 9 38 4
        13 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2890 ordered_query2550
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 38 9 4
        72 2 14 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2919 ordered_query0607
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0301_0654 :
    rowColumnCheck integerGrams directData pair0301 654 = true := by
  apply row_decoded_column integerGrams directData pair0301 pair0654
    654 pair_query0654.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair0654
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0301 pair0654
      4 43 10 39 0
      0 0 0 0
      pair_query0301.permutations pair_query0654.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0301 pair0654
        301 654 69 2 8 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0301 pair_query0654
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 10 39 43
        200 2 24 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0278 ordered_query2656
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 39 10 43
        141 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0307 ordered_query0713
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 10 39 4
        141 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2891 ordered_query2617
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 39 10 4
        200 2 14 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2920 ordered_query0674
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0301_0711 :
    rowColumnCheck integerGrams directData pair0301 711 = true := by
  apply row_decoded_column integerGrams directData pair0301 pair0711
    711 pair_query0711.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair0711
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0301 pair0711
      4 43 11 40 0
      0 0 0 0
      pair_query0301.permutations pair_query0711.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0301 pair0711
        301 711 69 2 8 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0301 pair_query0711
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 11 40 43
        192 2 24 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0279 ordered_query2723
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0677 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 40 11 43
        133 3 1 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0308 ordered_query0780
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 11 40 4
        133 3 13 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2892 ordered_query2684
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 40 11 4
        192 2 14 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2921 ordered_query0741
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0413 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0301_0767 :
    rowColumnCheck integerGrams directData pair0301 767 = true := by
  apply row_decoded_column integerGrams directData pair0301 pair0767
    767 pair_query0767.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair0767
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + ((-12648297200492626168200029325) + (57733260208285083762609634365 + (56544334180757666293273558335 + (-12648297200492626168200029325)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0301 pair0767
      4 43 12 41 (-184442809528552495319483134050)
      (-12648297200492626168200029325) 57733260208285083762609634365 56544334180757666293273558335 (-12648297200492626168200029325)
      pair_query0301.permutations pair_query0767.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0301 pair0767
        301 767 69 2 8 9 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0301 pair_query0767
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 41 43
        68 1 20 27 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0280 ordered_query2790
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0827 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 12 43
        1 1 4 6 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query0847
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 12 41 4
        1 1 16 14 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query2893 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0654 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 41 12 4
        68 1 37 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query2922 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1510 (by decide +kernel))
  · exact scalar030_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0301_1220 :
    rowColumnCheck integerGrams directData pair0301 1220 = true := by
  apply row_decoded_column integerGrams directData pair0301 pair1220
    1220 pair_query1220.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair1220
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0301 pair1220
      4 43 21 44 0
      0 0 0 0
      pair_query0301.permutations pair_query1220.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0301 pair1220
        301 1220 69 2 8 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0301 pair_query1220
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 21 44 43
        66 2 9 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0289 ordered_query2991
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 44 21 43
        7 3 0 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0312 ordered_query1450
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 21 44 4
        7 3 10 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2902 ordered_query2952
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 44 21 4
        66 2 5 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2925 ordered_query1411
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0158 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0301_1515 :
    rowColumnCheck integerGrams directData pair0301 1515 = true := by
  apply row_decoded_column integerGrams directData pair0301 pair1515
    1515 pair_query1515.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair1515
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0301 pair1515
      4 43 28 45 0
      0 0 0 0
      pair_query0301.permutations pair_query1515.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0301 pair1515
        301 1515 69 2 8 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0301 pair_query1515
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 45 43
        98 2 9 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0296 ordered_query3058
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 45 28 43
        39 3 0 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0313 ordered_query1919
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 28 45 4
        39 3 10 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2909 ordered_query3019
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 45 28 4
        98 2 5 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2926 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0158 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0301_1761 :
    rowColumnCheck integerGrams directData pair0301 1761 = true := by
  apply row_decoded_column integerGrams directData pair0301 pair1761
    1761 pair_query1761.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair1761
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0301 pair1761
      4 43 35 46 0
      0 0 0 0
      pair_query0301.permutations pair_query1761.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0301 pair1761
        301 1761 69 2 8 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0301 pair_query1761
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0119 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 35 46 43
        96 2 9 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0303 ordered_query3125
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0266 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 46 35 43
        37 3 0 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0314 ordered_query2388
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 35 46 4
        37 3 10 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2916 ordered_query3086
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 46 35 4
        96 2 5 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2927 ordered_query2349
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0158 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0301_2083 :
    rowColumnCheck integerGrams directData pair0301 2083 = true := by
  apply row_decoded_column integerGrams directData pair0301 pair2083
    2083 pair_query2083.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair2083
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-8754044484232528676503037730) + ((-34243527198477718498674462165) + ((-34242231940427512342629963675) + (-8754044484232528676503037730)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0301 pair2083
      4 43 47 62 181455657647865285794310501300
      (-8754044484232528676503037730) (-34243527198477718498674462165) (-34242231940427512342629963675) (-8754044484232528676503037730)
      pair_query0301.permutations pair_query2083.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0301 pair2083
        301 2083 69 2 8 10 14
        (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0301 pair_query2083
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 62 43
        21 2 1 26 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0315 ordered_query4197
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 62 47 43
        80 2 9 20 28
        (-1) (-1) (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0330 ordered_query3192
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 47 62 4
        80 2 25 18 28
        (-1) (-1) (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query2928 ordered_query4158
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0718 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 62 47 4
        21 2 23 10 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query2943 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0654 (by decide +kernel))
  · exact scalar047_00

theorem coefficient_0301_2154 :
    rowColumnCheck integerGrams directData pair0301 2154 = true := by
  apply row_decoded_column integerGrams directData pair0301 pair2154
    2154 pair_query2154.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair2154
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0301 pair2154
      4 43 51 63 0
      0 0 0 0
      pair_query0301.permutations pair_query2154.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0301 pair2154
        301 2154 69 2 8 12 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0301 pair_query2154
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 63 43
        17 1 4 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query4264
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0196 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 63 51 43
        84 2 8 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0331 ordered_query3460
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 51 63 4
        84 2 27 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2932 ordered_query4225
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0775 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 63 51 4
        17 1 26 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2944 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1054 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0301_2163 :
    rowColumnCheck integerGrams directData pair0301 2163 = true := by
  apply row_decoded_column integerGrams directData pair0301 pair2163
    2163 pair_query2163.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair2163
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34243527198477718498674462165 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34242231940427512342629963675))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0301 pair2163
      4 43 52 57 (-181455657647865285794310501300)
      34243527198477718498674462165 8754044484232528676503037730 8754044484232528676503037730 34242231940427512342629963675
      pair_query0301.permutations pair_query2163.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0301 pair2163
        301 2163 69 2 8 11 14
        (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0301 pair_query2163
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 52 57 43
        81 2 9 24 28
        (-1) (-1) 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0320 ordered_query3862
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0276 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 52 43
        20 2 1 22 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0325 ordered_query3527
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 52 57 4
        20 2 27 10 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query2933 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0766 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 57 52 4
        81 2 21 18 28
        (-1) (-1) 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query2938 ordered_query3488
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0606 (by decide +kernel))
  · exact scalar030_01

theorem coefficient_0301_2181 :
    rowColumnCheck integerGrams directData pair0301 2181 = true := by
  apply row_decoded_column integerGrams directData pair0301 pair2181
    2181 pair_query2181.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0301 pair2181
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0301 pair2181
      4 43 53 61 0
      0 0 0 0
      pair_query0301.permutations pair_query2181.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0301 pair2181
        301 2181 69 2 8 13 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0301 pair_query2181
        holo_map069 holo_dim2 holo_nums2
        entry_holo2_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 61 43
        85 2 8 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0321 ordered_query4130
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 53 43
        16 1 4 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query3594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 53 61 4
        16 1 36 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2934 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1454 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 61 53 4
        85 2 23 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2942 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0663 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0302_0302 :
    rowColumnCheck integerGrams directData pair0302 302 = true := by
  apply row_decoded_column integerGrams directData pair0302 pair0302
    302 pair_query0302.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair0302
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0302 pair0302
      4 44 4 44 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0302.permutations pair_query0302.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0302 pair0302
        302 302 7 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0302 pair_query0302
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 44 44
        0 0 4 44 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query2992
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 44 4 44
        7 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0312 ordered_query0312
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 4 44 4
        7 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query2952 ordered_query2952
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 44 4 4
        0 0 44 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2992 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2952 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0302_0977 :
    rowColumnCheck integerGrams directData pair0302 977 = true := by
  apply row_decoded_column integerGrams directData pair0302 pair0977
    977 pair_query0977.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair0977
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0302 pair0977
      4 44 16 41 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0302.permutations pair_query0977.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0302 pair0977
        302 977 7 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0302 pair_query0977
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 16 41 44
        6 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0284 ordered_query2791
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 16 44
        1 1 4 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query1116
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 16 41 4
        1 1 17 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2964 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0694 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 41 16 4
        6 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2989 ordered_query1076
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0302_1167 :
    rowColumnCheck integerGrams directData pair0302 1167 = true := by
  apply row_decoded_column integerGrams directData pair0302 pair1167
    1167 pair_query1167.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair1167
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0302 pair1167
      4 44 20 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0302.permutations pair_query1167.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0302 pair1167
        302 1167 7 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0302 pair_query1167
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 37 44
        2 1 4 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query2523
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 20 44
        5 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0305 ordered_query1384
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 20 37 4
        5 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2968 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 37 20 4
        2 1 17 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query2985 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0694 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0302_1219 :
    rowColumnCheck integerGrams directData pair0302 1219 = true := by
  apply row_decoded_column integerGrams directData pair0302 pair1219
    1219 pair_query1219.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair1219
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0302 pair1219
      4 44 21 43 0
      0 0 0 0
      pair_query0302.permutations pair_query1219.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0302 pair1219
        302 1219 7 3 0 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0302 pair_query1219
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 21 43 44
        66 2 9 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0289 ordered_query2925
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 21 44
        69 2 8 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0311 ordered_query1451
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 21 43 4
        69 2 14 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2969 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 43 21 4
        66 2 14 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2991 ordered_query1411
        mixed_map066 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0302_1263 :
    rowColumnCheck integerGrams directData pair0302 1263 = true := by
  apply row_decoded_column integerGrams directData pair0302 pair1263
    1263 pair_query1263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair1263
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0302 pair1263
      4 44 22 42 0
      0 0 0 0
      pair_query0302.permutations pair_query1263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0302 pair1263
        302 1263 7 3 0 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0302 pair_query1263
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 22 42 44
        70 2 8 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0290 ordered_query2858
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 42 22 44
        65 2 9 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0310 ordered_query1518
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 22 42 4
        65 2 14 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2970 ordered_query2818
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 42 22 4
        70 2 14 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2990 ordered_query1478
        mixed_map070 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0302_1477 :
    rowColumnCheck integerGrams directData pair0302 1477 = true := by
  apply row_decoded_column integerGrams directData pair0302 pair1477
    1477 pair_query1477.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair1477
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0302 pair1477
      4 44 27 46 0
      0 0 0 0
      pair_query0302.permutations pair_query1477.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0302 pair1477
        302 1477 7 3 0 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0302 pair_query1477
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 46 44
        34 1 4 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query3126
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 46 27 44
        37 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0314 ordered_query1853
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 27 46 4
        37 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2975 ordered_query3086
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 46 27 4
        34 1 27 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2994 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1094 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0302_1728 :
    rowColumnCheck integerGrams directData pair0302 1728 = true := by
  apply row_decoded_column integerGrams directData pair0302 pair1728
    1728 pair_query1728.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair1728
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0302 pair1728
      4 44 34 45 0
      0 0 0 0
      pair_query0302.permutations pair_query1728.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0302 pair1728
        302 1728 7 3 0 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0302 pair_query1728
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 45 44
        32 1 4 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query3059
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 45 34 44
        39 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0313 ordered_query2322
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 34 45 4
        39 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2982 ordered_query3019
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 45 34 4
        32 1 37 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2993 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1494 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0302_2155 :
    rowColumnCheck integerGrams directData pair0302 2155 = true := by
  apply row_decoded_column integerGrams directData pair0302 pair2155
    2155 pair_query2155.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair2155
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0302 pair2155
      4 44 51 64 0
      0 0 0 0
      pair_query0302.permutations pair_query2155.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0302 pair2155
        302 2155 7 3 0 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0302 pair_query2155
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 64 44
        17 1 4 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query4332
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 64 51 44
        22 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0332 ordered_query3461
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 51 64 4
        22 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2999 ordered_query4292
        First066Data.first066_mixed_map022 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 64 51 4
        17 1 27 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3012 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1094 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0302_2194 :
    rowColumnCheck integerGrams directData pair0302 2194 = true := by
  apply row_decoded_column integerGrams directData pair0302 pair2194
    2194 pair_query2194.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0302 pair2194
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0302 pair2194
      4 44 54 61 0
      0 0 0 0
      pair_query0302.permutations pair_query2194.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0302 pair2194
        302 2194 7 3 0 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0302 pair_query2194
        holo_map007 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 54 61 44
        23 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0322 ordered_query4131
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 54 44
        16 1 4 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query3662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 54 61 4
        16 1 37 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3002 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 61 54 4
        23 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3009 ordered_query3622
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0303_0303 :
    rowColumnCheck integerGrams directData pair0303 303 = true := by
  apply row_decoded_column integerGrams directData pair0303 pair0303
    303 pair_query0303.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0303 pair0303
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0303 pair0303
      4 45 4 45 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0303.permutations pair_query0303.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0303 pair0303
        303 303 39 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0303 pair_query0303
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 45 45
        0 0 4 45 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 45 4 45
        39 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0313 ordered_query0313
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 4 45 4
        39 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3019 ordered_query3019
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 4 4
        0 0 45 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3060 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3019 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0303_1176 :
    rowColumnCheck integerGrams directData pair0303 1176 = true := by
  apply row_decoded_column integerGrams directData pair0303 pair1176
    1176 pair_query1176.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0303 pair1176
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0303 pair1176
      4 45 20 46 0
      0 0 0 0
      pair_query0303.permutations pair_query1176.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0303 pair1176
        303 1176 39 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0303 pair_query1176
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 46 45
        2 1 4 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query3127
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 46 20 45
        37 3 0 6 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0314 ordered_query1385
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 20 46 4
        37 3 12 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3035 ordered_query3086
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 46 20 4
        2 1 27 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3061 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1094 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0303_1306 :
    rowColumnCheck integerGrams directData pair0303 1306 = true := by
  apply row_decoded_column integerGrams directData pair0303 pair1306
    1306 pair_query1306.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0303 pair1306
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0303 pair1306
      4 45 23 41 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0303.permutations pair_query1306.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0303 pair1306
        303 1306 39 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0303 pair_query1306
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 23 41 45
        38 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0291 ordered_query2792
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 23 45
        1 1 4 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query1586
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 23 41 4
        1 1 18 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3038 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0734 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 41 23 4
        38 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3056 ordered_query1545
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0303_1468 :
    rowColumnCheck integerGrams directData pair0303 1468 = true := by
  apply row_decoded_column integerGrams directData pair0303 pair1468
    1468 pair_query1468.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0303 pair1468
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0303 pair1468
      4 45 27 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0303.permutations pair_query1468.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0303 pair1468
        303 1468 39 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0303 pair_query1468
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 37 45
        34 1 4 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query2524
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 27 45
        5 2 1 6 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0305 ordered_query1854
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 27 37 4
        5 2 15 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3042 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 37 27 4
        34 1 17 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3052 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0694 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0303_1513 :
    rowColumnCheck integerGrams directData pair0303 1513 = true := by
  apply row_decoded_column integerGrams directData pair0303 pair1513
    1513 pair_query1513.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0303 pair1513
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0303 pair1513
      4 45 28 43 0
      0 0 0 0
      pair_query0303.permutations pair_query1513.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0303 pair1513
        303 1513 39 3 0 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0303 pair_query1513
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 28 43 45
        98 2 9 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0296 ordered_query2926
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 28 45
        69 2 8 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0311 ordered_query1921
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 28 43 4
        69 2 15 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3043 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 43 28 4
        98 2 14 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3058 ordered_query1880
        mixed_map098 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0303_1550 :
    rowColumnCheck integerGrams directData pair0303 1550 = true := by
  apply row_decoded_column integerGrams directData pair0303 pair1550
    1550 pair_query1550.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0303 pair1550
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0303 pair1550
      4 45 29 42 0
      0 0 0 0
      pair_query0303.permutations pair_query1550.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0303 pair1550
        303 1550 39 3 0 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0303 pair_query1550
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 29 42 45
        102 2 8 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0297 ordered_query2859
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 42 29 45
        65 2 9 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0310 ordered_query1988
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 29 42 4
        65 2 15 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3044 ordered_query2818
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 42 29 4
        102 2 14 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3057 ordered_query1947
        mixed_map102 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0303_1727 :
    rowColumnCheck integerGrams directData pair0303 1727 = true := by
  apply row_decoded_column integerGrams directData pair0303 pair1727
    1727 pair_query1727.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0303 pair1727
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0303 pair1727
      4 45 34 44 0
      0 0 0 0
      pair_query0303.permutations pair_query1727.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0303 pair1727
        303 1727 39 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0303 pair_query1727
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 44 45
        32 1 4 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query2993
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0197 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 44 34 45
        7 3 0 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0312 ordered_query2323
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 34 44 4
        7 3 12 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3049 ordered_query2952
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 44 34 4
        32 1 27 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3059 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1094 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0303_2156 :
    rowColumnCheck integerGrams directData pair0303 2156 = true := by
  apply row_decoded_column integerGrams directData pair0303 pair2156
    2156 pair_query2156.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0303 pair2156
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0303 pair2156
      4 45 51 65 0
      0 0 0 0
      pair_query0303.permutations pair_query2156.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0303 pair2156
        303 2156 39 3 0 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0303 pair_query2156
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 65 45
        17 1 4 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query4400
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0198 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 65 51 45
        54 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0333 ordered_query3462
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 51 65 4
        54 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3066 ordered_query4359
        First066Data.first066_mixed_map054 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 65 51 4
        17 1 28 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3080 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1134 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0303_2206 :
    rowColumnCheck integerGrams directData pair0303 2206 = true := by
  apply row_decoded_column integerGrams directData pair0303 pair2206
    2206 pair_query2206.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0303 pair2206
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0303 pair2206
      4 45 55 61 0
      0 0 0 0
      pair_query0303.permutations pair_query2206.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0303 pair2206
        303 2206 39 3 0 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0303 pair_query2206
        holo_map039 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 55 61 45
        55 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0323 ordered_query4132
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 55 45
        16 1 4 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query3730
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 55 61 4
        16 1 38 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3070 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 61 55 4
        55 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3076 ordered_query3689
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0304_0304 :
    rowColumnCheck integerGrams directData pair0304 304 = true := by
  apply row_decoded_column integerGrams directData pair0304 pair0304
    304 pair_query0304.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0304 pair0304
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0304 pair0304
      4 46 4 46 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0304.permutations pair_query0304.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0304 pair0304
        304 304 37 3 0 0 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0304 pair_query0304
        holo_map037 holo_dim3 holo_nums3
        entry_holo3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 46 46
        0 0 4 46 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query3128
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 46 4 46
        37 3 0 0 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0314 ordered_query0314
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 4 46 4
        37 3 11 11 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3086 ordered_query3086
        First066Data.first066_mixed_map037 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0209 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 46 4 4
        0 0 46 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3128 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3086 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0304_1175 :
    rowColumnCheck integerGrams directData pair0304 1175 = true := by
  apply row_decoded_column integerGrams directData pair0304 pair1175
    1175 pair_query1175.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0304 pair1175
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0304 pair1175
      4 46 20 45 0
      0 0 0 0
      pair_query0304.permutations pair_query1175.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0304 pair1175
        304 1175 37 3 0 6 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0304 pair_query1175
        holo_map037 holo_dim3 holo_nums3
        entry_holo3_0006 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 45 46
        2 1 4 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query3061
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 45 20 46
        39 3 0 5 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0313 ordered_query1386
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 20 45 4
        39 3 13 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3102 ordered_query3019
        mixed_map039 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 45 20 4
        2 1 37 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3127 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1494 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0304_1475 :
    rowColumnCheck integerGrams directData pair0304 1475 = true := by
  apply row_decoded_column integerGrams directData pair0304 pair1475
    1475 pair_query1475.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0304 pair1475
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0304 pair1475
      4 46 27 44 0
      0 0 0 0
      pair_query0304.permutations pair_query1475.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0304 pair1475
        304 1475 37 3 0 5 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0304 pair_query1475
        holo_map037 holo_dim3 holo_nums3
        entry_holo3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 44 46
        34 1 4 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query2994
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 44 27 46
        7 3 0 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0312 ordered_query1855
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0005 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 27 44 4
        7 3 13 11 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3109 ordered_query2952
        mixed_map007 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 44 27 4
        34 1 37 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3126 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1494 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0304_1586 :
    rowColumnCheck integerGrams directData pair0304 1586 = true := by
  apply row_decoded_column integerGrams directData pair0304 pair1586
    1586 pair_query1586.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0304 pair1586
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0304 pair1586
      4 46 30 41 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0304.permutations pair_query1586.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0304 pair1586
        304 1586 37 3 0 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0304 pair_query1586
        holo_map037 holo_dim3 holo_nums3
        entry_holo3_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 30 41 46
        36 2 1 5 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0298 ordered_query2793
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 30 46
        1 1 4 9 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query2056
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 30 41 4
        1 1 19 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3112 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0774 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 41 30 4
        36 2 14 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3123 ordered_query2014
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0402 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0304_1720 :
    rowColumnCheck integerGrams directData pair0304 1720 = true := by
  apply row_decoded_column integerGrams directData pair0304 pair1720
    1720 pair_query1720.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0304 pair1720
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0304 pair1720
      4 46 34 37 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0304.permutations pair_query1720.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0304 pair1720
        304 1720 37 3 0 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0304 pair_query1720
        holo_map037 holo_dim3 holo_nums3
        entry_holo3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 37 46
        32 1 4 7 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query2525
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 34 46
        5 2 1 7 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0305 ordered_query2324
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 34 37 4
        5 2 16 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3116 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 37 34 4
        32 1 17 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3119 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0694 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0304_1758 :
    rowColumnCheck integerGrams directData pair0304 1758 = true := by
  apply row_decoded_column integerGrams directData pair0304 pair1758
    1758 pair_query1758.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0304 pair1758
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0304 pair1758
      4 46 35 43 0
      0 0 0 0
      pair_query0304.permutations pair_query1758.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0304 pair1758
        304 1758 37 3 0 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0304 pair_query1758
        holo_map037 holo_dim3 holo_nums3
        entry_holo3_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 35 43 46
        96 2 9 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0303 ordered_query2927
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 35 46
        69 2 8 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0311 ordered_query2391
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 35 43 4
        69 2 16 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3117 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 43 35 4
        96 2 14 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3125 ordered_query2349
        First066Data.first066_mixed_map096 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0410 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0304_1788 :
    rowColumnCheck integerGrams directData pair0304 1788 = true := by
  apply row_decoded_column integerGrams directData pair0304 pair1788
    1788 pair_query1788.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0304 pair1788
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0304 pair1788
      4 46 36 42 0
      0 0 0 0
      pair_query0304.permutations pair_query1788.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0304 pair1788
        304 1788 37 3 0 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0304 pair_query1788
        holo_map037 holo_dim3 holo_nums3
        entry_holo3_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 36 42 46
        100 2 8 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0304 ordered_query2860
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 42 36 46
        65 2 9 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0310 ordered_query2458
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 36 42 4
        65 2 16 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3118 ordered_query2818
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0466 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 42 36 4
        100 2 14 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3124 ordered_query2416
        First066Data.first066_mixed_map100 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0411 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0304_2157 :
    rowColumnCheck integerGrams directData pair0304 2157 = true := by
  apply row_decoded_column integerGrams directData pair0304 pair2157
    2157 pair_query2157.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0304 pair2157
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0304 pair2157
      4 46 51 66 0
      0 0 0 0
      pair_query0304.permutations pair_query2157.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0304 pair2157
        304 2157 37 3 0 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0304 pair_query2157
        holo_map037 holo_dim3 holo_nums3
        entry_holo3_0007 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 66 46
        17 1 4 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query4468
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0199 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 66 51 46
        52 3 0 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0334 ordered_query3463
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 51 66 4
        52 3 17 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3133 ordered_query4426
        First066Data.first066_mixed_map052 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 66 51 4
        17 1 29 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3148 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1174 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0304_2217 :
    rowColumnCheck integerGrams directData pair0304 2217 = true := by
  apply row_decoded_column integerGrams directData pair0304 pair2217
    2217 pair_query2217.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0304 pair2217
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0304 pair2217
      4 46 56 61 0
      0 0 0 0
      pair_query0304.permutations pair_query2217.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0304 pair2217
        304 2217 37 3 0 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0304 pair_query2217
        holo_map037 holo_dim3 holo_nums3
        entry_holo3_0008 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 56 61 46
        53 3 0 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0324 ordered_query4133
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 56 46
        16 1 4 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query3798
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 56 61 4
        16 1 39 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3138 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1574 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 61 56 4
        53 3 15 11 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3143 ordered_query3756
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0305_0051 :
    rowColumnCheck integerGrams directData pair0305 51 = true := by
  apply row_decoded_column integerGrams directData pair0305 pair0051
    51 pair_query0051.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair0051
    23865452385123749400000000000 0 4
    (67398836537597635182308316120 + ((-39631453122590399246896669950) + ((-41798869916455917144257488110) + ((-39631453122590399246896669950) + (-41798869916455917144257488110)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0305 pair0051
      4 47 0 51 67398836537597635182308316120
      (-39631453122590399246896669950) (-41798869916455917144257488110) (-39631453122590399246896669950) (-41798869916455917144257488110)
      pair_query0305.permutations pair_query0051.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0305 pair0051
        305 51 21 2 1 0 14
        1 1 67398836537597635182308316120 67398836537597635182308316120
        _ _ IntegerQuarticData.holo2 pair_query0305 pair_query0051
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 0 51 47
        4 1 10 18 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query0268 ordered_query3464
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 0 47
        17 1 4 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query0319 ordered_query0047
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 0 51 4
        17 1 10 14 40
        1 1 (-39631453122590399246896669950) (-39631453122590399246896669950) IntegerQuarticData.mixed1
        ordered_query3149 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 51 0 4
        4 1 8 0 40
        1 1 (-41798869916455917144257488110) (-41798869916455917144257488110) IntegerQuarticData.mixed1
        ordered_query3200 ordered_query0004
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0320 (by decide +kernel))
  · exact scalar030_05

theorem coefficient_0305_0305 :
    rowColumnCheck integerGrams directData pair0305 305 = true := by
  apply row_decoded_column integerGrams directData pair0305 pair0305
    305 pair_query0305.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair0305
    23865452385123749400000000000 16 4
    (59470379323669476077822786880 + (47205546730511225992418442960 + (66251977918396532368670163600 + (66251977918396532368670163600 + 47205546730511225992418442960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0305 pair0305
      4 47 4 47 59470379323669476077822786880
      47205546730511225992418442960 66251977918396532368670163600 66251977918396532368670163600 47205546730511225992418442960
      pair_query0305.permutations pair_query0305.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0305 pair0305
        305 305 21 2 1 1 14
        1 1 59470379323669476077822786880 59470379323669476077822786880
        _ _ IntegerQuarticData.holo2 pair_query0305 pair_query0305
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 47 47
        0 0 4 47 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query0272 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 4 47
        21 2 1 1 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query0315 ordered_query0315
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 4 47 4
        21 2 10 10 28
        1 1 66251977918396532368670163600 66251977918396532368670163600 IntegerQuarticData.mixed2
        ordered_query3153 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0290 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 4 4
        0 0 47 4 67
        1 1 47205546730511225992418442960 47205546730511225992418442960 IntegerQuarticData.mixed0
        ordered_query3196 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3153 (by decide +kernel))
  · exact scalar030_07

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0305_0368 :
    rowColumnCheck integerGrams directData pair0305 368 = true := by
  apply row_decoded_column integerGrams directData pair0305 pair0368
    368 pair_query0368.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair0368
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0305 pair0368
      4 47 5 48 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0305.permutations pair_query0368.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0305 pair0368
        305 368 21 2 1 2 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0305 pair_query0368
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 48 47
        8 1 1 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query3263
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 48 5 47
        29 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0316 ordered_query0382
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 5 48 4
        29 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3154 ordered_query3220
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 48 5 4
        8 1 8 11 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3197 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0331 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0305_0430 :
    rowColumnCheck integerGrams directData pair0305 430 = true := by
  apply row_decoded_column integerGrams directData pair0305 pair0430
    430 pair_query0430.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair0430
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0305 pair0430
      4 47 6 49 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0305.permutations pair_query0430.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0305 pair0430
        305 430 21 2 1 3 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0305 pair_query0430
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 49 47
        136 1 1 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query3330
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 49 6 47
        157 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0317 ordered_query0449
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 6 49 4
        157 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3155 ordered_query3287
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 49 6 4
        136 1 8 11 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3198 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0331 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0305_0491 :
    rowColumnCheck integerGrams directData pair0305 491 = true := by
  apply row_decoded_column integerGrams directData pair0305 pair0491
    491 pair_query0491.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair0491
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0305 pair0491
      4 47 7 50 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0305.permutations pair_query0491.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0305 pair0491
        305 491 21 2 1 4 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0305 pair_query0491
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 50 47
        128 1 1 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query3397
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 50 7 47
        149 3 1 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0318 ordered_query0516
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 7 50 4
        149 3 7 8 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3156 ordered_query3354
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0134 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 50 7 4
        128 1 8 11 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3199 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0331 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0305_0553 :
    rowColumnCheck integerGrams directData pair0305 553 = true := by
  apply row_decoded_column integerGrams directData pair0305 pair0553
    553 pair_query0553.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair0553
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0305 pair0553
      4 47 8 53 0
      0 0 0 0
      pair_query0305.permutations pair_query0553.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0305 pair0553
        305 553 21 2 1 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0305 pair_query0553
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 8 53 47
        64 1 30 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0276 ordered_query3598
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1218 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 8 47
        85 2 8 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0321 ordered_query0583
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 8 53 4
        85 2 10 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3157 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 53 8 4
        64 1 8 20 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3202 ordered_query0540
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0340 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0305_0778 :
    rowColumnCheck integerGrams directData pair0305 778 = true := by
  apply row_decoded_column integerGrams directData pair0305 pair0778
    778 pair_query0778.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair0778
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0305 pair0778
      4 47 12 52 0
      0 0 0 0
      pair_query0305.permutations pair_query0778.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0305 pair0778
        305 778 21 2 1 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0305 pair_query0778
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 12 52 47
        68 1 20 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0280 ordered_query3531
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0818 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 52 12 47
        81 2 9 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0320 ordered_query0851
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 12 52 4
        81 2 10 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3161 ordered_query3488
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 52 12 4
        68 1 8 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3201 ordered_query0808
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0350 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0305_1184 :
    rowColumnCheck integerGrams directData pair0305 1184 = true := by
  apply row_decoded_column integerGrams directData pair0305 pair1184
    1184 pair_query1184.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair1184
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0305 pair1184
      4 47 20 54 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0305.permutations pair_query1184.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0305 pair1184
        305 1184 21 2 1 5 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0305 pair_query1184
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 20 54 47
        2 1 4 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0288 ordered_query3665
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 54 20 47
        23 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0322 ordered_query1387
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 20 54 4
        23 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3169 ordered_query3622
        mixed_map023 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 54 20 4
        2 1 8 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3203 ordered_query1344
        First066Data.first066_mixed_map002 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0334 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0305_1486 :
    rowColumnCheck integerGrams directData pair0305 1486 = true := by
  apply row_decoded_column integerGrams directData pair0305 pair1486
    1486 pair_query1486.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair1486
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0305 pair1486
      4 47 27 55 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0305.permutations pair_query1486.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0305 pair1486
        305 1486 21 2 1 6 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0305 pair_query1486
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 27 55 47
        34 1 4 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0295 ordered_query3732
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 55 27 47
        55 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0323 ordered_query1856
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 27 55 4
        55 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3176 ordered_query3689
        mixed_map055 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 55 27 4
        34 1 8 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3204 ordered_query1813
        First066Data.first066_mixed_map034 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0334 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0305_1739 :
    rowColumnCheck integerGrams directData pair0305 1739 = true := by
  apply row_decoded_column integerGrams directData pair0305 pair1739
    1739 pair_query1739.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair1739
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0305 pair1739
      4 47 34 56 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0305.permutations pair_query1739.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0305 pair1739
        305 1739 21 2 1 7 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0305 pair_query1739
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 34 56 47
        32 1 4 18 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0302 ordered_query3799
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 56 34 47
        53 3 0 2 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0324 ordered_query2325
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 34 56 4
        53 3 7 11 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3183 ordered_query3756
        First066Data.first066_mixed_map053 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0137 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 56 34 4
        32 1 8 14 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3205 ordered_query2282
        First066Data.first066_mixed_map032 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0334 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0305_1837 :
    rowColumnCheck integerGrams directData pair0305 1837 = true := by
  apply row_decoded_column integerGrams directData pair0305 pair1837
    1837 pair_query1837.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair1837
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0305 pair1837
      4 47 37 61 0
      0 0 0 0
      pair_query0305.permutations pair_query1837.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0305 pair1837
        305 1837 21 2 1 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0305 pair_query1837
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 37 61 47
        5 2 1 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0305 ordered_query4134
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 37 47
        16 1 4 30 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query2526
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 37 61 4
        16 1 20 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3186 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0814 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 61 37 4
        5 2 20 10 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3210 ordered_query2483
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0305_1943 :
    rowColumnCheck integerGrams directData pair0305 1943 = true := by
  apply row_decoded_column integerGrams directData pair0305 pair1943
    1943 pair_query1943.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair1943
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0305 pair1943
      4 47 41 57 0
      0 0 0 0
      pair_query0305.permutations pair_query1943.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0305 pair1943
        305 1943 21 2 1 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0305 pair_query1943
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 57 47
        1 1 4 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query3866
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 57 41 47
        20 2 1 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0325 ordered_query2794
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 41 57 4
        20 2 20 10 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3190 ordered_query3823
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0570 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 57 41 4
        1 1 20 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3206 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0814 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0305_1974 :
    rowColumnCheck integerGrams directData pair0305 1974 = true := by
  apply row_decoded_column integerGrams directData pair0305 pair1974
    1974 pair_query1974.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair1974
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0305 pair1974
      4 47 42 63 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0305.permutations pair_query1974.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0305 pair1974
        305 1974 21 2 1 12 14
        1 (-1) 48757056057902854962638029692 (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0305 pair_query1974
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 42 63 47
        65 2 9 25 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0310 ordered_query4268
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 63 42 47
        84 2 8 25 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0331 ordered_query2861
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 42 63 4
        84 2 20 19 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3191 ordered_query4225
        First066Data.first066_mixed_map084 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 63 42 4
        65 2 20 18 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query3212 ordered_query2818
        mixed_map065 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0578 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0305_1997 :
    rowColumnCheck integerGrams directData pair0305 1997 = true := by
  apply row_decoded_column integerGrams directData pair0305 pair1997
    1997 pair_query1997.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0305 pair1997
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0305 pair1997
      4 47 43 62 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0305.permutations pair_query1997.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0305 pair1997
        305 1997 21 2 1 13 14
        1 (-1) (-48757056057902854962638029692) 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0305 pair_query1997
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 43 62 47
        69 2 8 25 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0311 ordered_query4201
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 62 43 47
        80 2 9 25 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0330 ordered_query2928
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 43 62 4
        80 2 20 18 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3192 ordered_query4158
        First066Data.first066_mixed_map080 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0578 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 62 43 4
        69 2 20 19 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query3211 ordered_query2885
        mixed_map069 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0579 (by decide +kernel))
  · exact scalar056_12

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0306_0117 :
    rowColumnCheck integerGrams directData pair0306 117 = true := by
  apply row_decoded_column integerGrams directData pair0306 pair0117
    117 pair_query0117.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0306 pair0117
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0306 pair0117
      4 48 1 51 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0306.permutations pair_query0117.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0306 pair0117
        306 117 29 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0306 pair_query0117
        holo_map029 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 1 51 48
        12 2 10 15 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0269 ordered_query3465
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 1 48
        17 1 4 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query0115
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 1 51 4
        17 1 11 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3217 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0454 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 51 1 4
        12 2 6 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3267 ordered_query0071
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0169 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0306_0306 :
    rowColumnCheck integerGrams directData pair0306 306 = true := by
  apply row_decoded_column integerGrams directData pair0306 pair0306
    306 pair_query0306.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0306 pair0306
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0306 pair0306
      4 48 4 48 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0306.permutations pair_query0306.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0306 pair0306
        306 306 29 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0306 pair_query0306
        holo_map029 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 48 48
        0 0 4 48 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query3264
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 48 4 48
        29 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0316 ordered_query0316
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 4 48 4
        29 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3220 ordered_query3220
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 48 4 4
        0 0 48 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3264 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3220 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0306_0367 :
    rowColumnCheck integerGrams directData pair0306 367 = true := by
  apply row_decoded_column integerGrams directData pair0306 pair0367
    367 pair_query0367.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0306 pair0367
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0306 pair0367
      4 48 5 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0306.permutations pair_query0367.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0306 pair0367
        306 367 29 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0306 pair_query0367
        holo_map029 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 47 48
        8 1 1 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query3197
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 5 48
        21 2 1 2 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0315 ordered_query0383
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 5 47 4
        21 2 11 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3221 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 47 5 4
        8 1 18 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3263 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0731 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0306_0431 :
    rowColumnCheck integerGrams directData pair0306 431 = true := by
  apply row_decoded_column integerGrams directData pair0306 pair0431
    431 pair_query0431.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0306 pair0431
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0306 pair0431
      4 48 6 50 0
      0 0 0 0
      pair_query0306.permutations pair_query0431.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0306 pair0431
        306 431 29 3 1 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0306 pair_query0431
        holo_map029 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 50 48
        136 1 1 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query3398
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 50 6 48
        149 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0318 ordered_query0450
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 6 50 4
        149 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3222 ordered_query3354
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 50 6 4
        136 1 28 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3266 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1131 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0306_0490 :
    rowColumnCheck integerGrams directData pair0306 490 = true := by
  apply row_decoded_column integerGrams directData pair0306 pair0490
    490 pair_query0490.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0306 pair0490
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0306 pair0490
      4 48 7 49 0
      0 0 0 0
      pair_query0306.permutations pair_query0490.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0306 pair0490
        306 490 29 3 1 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0306 pair_query0490
        holo_map029 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 49 48
        128 1 1 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query3331
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 49 7 48
        157 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0317 ordered_query0517
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 7 49 4
        157 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3223 ordered_query3287
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 49 7 4
        128 1 38 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3265 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1531 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0306_0611 :
    rowColumnCheck integerGrams directData pair0306 611 = true := by
  apply row_decoded_column integerGrams directData pair0306 pair0611
    611 pair_query0611.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0306 pair0611
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0306 pair0611
      4 48 9 53 0
      0 0 0 0
      pair_query0306.permutations pair_query0611.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0306 pair0611
        306 611 29 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0306 pair_query0611
        holo_map029 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 9 53 48
        72 2 24 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0277 ordered_query3599
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0687 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 9 48
        85 2 8 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0321 ordered_query0651
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 9 53 4
        85 2 11 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3225 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0327 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 53 9 4
        72 2 6 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3269 ordered_query0607
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0189 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0306_0832 :
    rowColumnCheck integerGrams directData pair0306 832 = true := by
  apply row_decoded_column integerGrams directData pair0306 pair0832
    832 pair_query0832.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0306 pair0832
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0306 pair0832
      4 48 13 52 0
      0 0 0 0
      pair_query0306.permutations pair_query0832.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0306 pair0832
        306 832 29 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0306 pair_query0832
        holo_map029 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 13 52 48
        76 2 20 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0281 ordered_query3532
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 52 13 48
        81 2 9 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0320 ordered_query0919
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 13 52 4
        81 2 11 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3229 ordered_query3488
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0326 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 52 13 4
        76 2 6 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3268 ordered_query0875
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0306_1866 :
    rowColumnCheck integerGrams directData pair0306 1866 = true := by
  apply row_decoded_column integerGrams directData pair0306 pair1866
    1866 pair_query1866.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0306 pair1866
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0306 pair1866
      4 48 38 61 0
      0 0 0 0
      pair_query0306.permutations pair_query1866.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0306 pair1866
        306 1866 29 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0306 pair_query1866
        holo_map029 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 38 61 48
        13 3 1 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0306 ordered_query4135
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 38 48
        16 1 4 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query2594
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 38 61 4
        16 1 21 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3254 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0854 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 61 38 4
        13 3 14 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3277 ordered_query2550
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0306_1944 :
    rowColumnCheck integerGrams directData pair0306 1944 = true := by
  apply row_decoded_column integerGrams directData pair0306 pair1944
    1944 pair_query1944.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0306 pair1944
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0306 pair1944
      4 48 41 58 0
      0 0 0 0
      pair_query0306.permutations pair_query1944.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0306 pair1944
        306 1944 29 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0306 pair_query1944
        holo_map029 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 58 48
        1 1 4 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query3934
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 58 41 48
        28 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0326 ordered_query2795
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 41 58 4
        28 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3257 ordered_query3890
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 58 41 4
        1 1 21 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3274 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0854 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0307_0182 :
    rowColumnCheck integerGrams directData pair0307 182 = true := by
  apply row_decoded_column integerGrams directData pair0307 pair0182
    182 pair_query0182.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0307 pair0182
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0307 pair0182
      4 49 2 51 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0307.permutations pair_query0182.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0307 pair0182
        307 182 157 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0307 pair_query0182
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 2 51 49
        140 2 10 15 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0270 ordered_query3466
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 2 49
        17 1 4 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query0183
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 2 51 4
        17 1 12 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3285 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 51 2 4
        140 2 6 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3334 ordered_query0138
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0169 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0307_0307 :
    rowColumnCheck integerGrams directData pair0307 307 = true := by
  apply row_decoded_column integerGrams directData pair0307 pair0307
    307 pair_query0307.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0307 pair0307
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0307 pair0307
      4 49 4 49 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0307.permutations pair_query0307.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0307 pair0307
        307 307 157 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0307 pair_query0307
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 49 49
        0 0 4 49 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 49 4 49
        157 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0317 ordered_query0317
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 4 49 4
        157 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3287 ordered_query3287
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 4 4
        0 0 49 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3332 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3287 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0307_0370 :
    rowColumnCheck integerGrams directData pair0307 370 = true := by
  apply row_decoded_column integerGrams directData pair0307 pair0370
    370 pair_query0370.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0307 pair0370
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0307 pair0370
      4 49 5 50 0
      0 0 0 0
      pair_query0307.permutations pair_query0370.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0307 pair0370
        307 370 157 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0307 pair_query0370
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 50 49
        8 1 1 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query3399
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 50 5 49
        149 3 1 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0318 ordered_query0384
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 5 50 4
        149 3 9 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3288 ordered_query3354
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 50 5 4
        8 1 28 11 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3333 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1131 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0307_0428 :
    rowColumnCheck integerGrams directData pair0307 428 = true := by
  apply row_decoded_column integerGrams directData pair0307 pair0428
    428 pair_query0428.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0307 pair0428
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0307 pair0428
      4 49 6 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0307.permutations pair_query0428.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0307 pair0428
        307 428 157 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0307 pair_query0428
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 47 49
        136 1 1 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query3198
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 6 49
        21 2 1 3 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0315 ordered_query0451
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 6 47 4
        21 2 12 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3289 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 47 6 4
        136 1 18 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3330 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0731 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0307_0489 :
    rowColumnCheck integerGrams directData pair0307 489 = true := by
  apply row_decoded_column integerGrams directData pair0307 pair0489
    489 pair_query0489.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0307 pair0489
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0307 pair0489
      4 49 7 48 0
      0 0 0 0
      pair_query0307.permutations pair_query0489.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0307 pair0489
        307 489 157 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0307 pair_query0489
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 48 49
        128 1 1 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query3265
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 48 7 49
        29 3 1 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0316 ordered_query0518
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 7 48 4
        29 3 9 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3290 ordered_query3220
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 48 7 4
        128 1 28 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3331 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1131 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0307_0668 :
    rowColumnCheck integerGrams directData pair0307 668 = true := by
  apply row_decoded_column integerGrams directData pair0307 pair0668
    668 pair_query0668.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0307 pair0668
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0307 pair0668
      4 49 10 53 0
      0 0 0 0
      pair_query0307.permutations pair_query0668.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0307 pair0668
        307 668 157 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0307 pair_query0668
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 10 53 49
        200 2 24 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0278 ordered_query3600
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0687 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 10 49
        85 2 8 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0321 ordered_query0719
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 10 53 4
        85 2 12 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3293 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 53 10 4
        200 2 6 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3336 ordered_query0674
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0189 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0307_0885 :
    rowColumnCheck integerGrams directData pair0307 885 = true := by
  apply row_decoded_column integerGrams directData pair0307 pair0885
    885 pair_query0885.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0307 pair0885
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0307 pair0885
      4 49 14 52 0
      0 0 0 0
      pair_query0307.permutations pair_query0885.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0307 pair0885
        307 885 157 3 1 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0307 pair_query0885
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0015 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 14 52 49
        204 2 20 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0282 ordered_query3533
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0575 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 52 14 49
        81 2 9 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0320 ordered_query0987
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 14 52 4
        81 2 12 18 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3297 ordered_query3488
        mixed_map081 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 52 14 4
        204 2 6 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3335 ordered_query0942
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0193 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0307_1894 :
    rowColumnCheck integerGrams directData pair0307 1894 = true := by
  apply row_decoded_column integerGrams directData pair0307 pair1894
    1894 pair_query1894.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0307 pair1894
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0307 pair1894
      4 49 39 61 0
      0 0 0 0
      pair_query0307.permutations pair_query1894.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0307 pair1894
        307 1894 157 3 1 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0307 pair_query1894
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0016 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 39 61 49
        141 3 1 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0307 ordered_query4136
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 61 39 49
        16 1 4 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0329 ordered_query2662
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 39 61 4
        16 1 22 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3322 ordered_query4091
        First066Data.first066_mixed_map016 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0894 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 61 39 4
        141 3 14 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3344 ordered_query2617
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0307_1945 :
    rowColumnCheck integerGrams directData pair0307 1945 = true := by
  apply row_decoded_column integerGrams directData pair0307 pair1945
    1945 pair_query1945.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0307 pair1945
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0307 pair1945
      4 49 41 59 0
      0 0 0 0
      pair_query0307.permutations pair_query1945.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0307 pair1945
        307 1945 157 3 1 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0307 pair_query1945
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 41 59 49
        1 1 4 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0309 ordered_query4002
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 59 41 49
        156 3 1 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0327 ordered_query2796
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 41 59 4
        156 3 14 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3324 ordered_query3957
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0260 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 59 41 4
        1 1 22 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3342 ordered_query2751
        First066Data.first066_mixed_map001 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0894 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0308_0246 :
    rowColumnCheck integerGrams directData pair0308 246 = true := by
  apply row_decoded_column integerGrams directData pair0308 pair0246
    246 pair_query0246.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0308 pair0246
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (664548466124866358826300510 + (418479029824156135495560900 + ((-401370252770056874005651950) + 664548466124866358826300510))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0308 pair0246
      4 50 3 51 (-96808015249798829579142509970)
      664548466124866358826300510 418479029824156135495560900 (-401370252770056874005651950) 664548466124866358826300510
      pair_query0308.permutations pair_query0246.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0308 pair0246
        308 246 149 3 1 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0308 pair_query0246
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0009 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 3 51 50
        132 2 10 15 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0271 ordered_query3467
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 51 3 50
        17 1 4 3 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0319 ordered_query0251
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 3 51 4
        17 1 13 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3353 ordered_query3421
        First066Data.first066_mixed_map017 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 51 3 4
        132 2 6 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3401 ordered_query0205
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0169 (by decide +kernel))
  · exact scalar030_04

theorem coefficient_0308_0308 :
    rowColumnCheck integerGrams directData pair0308 308 = true := by
  apply row_decoded_column integerGrams directData pair0308 pair0308
    308 pair_query0308.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0308 pair0308
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64682748180780454786809397650 + (64675141289472036797976301800 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0308 pair0308
      4 50 4 50 199164090613591000243996319670
      (-21068275731179249514391009560) 64682748180780454786809397650 64675141289472036797976301800 (-21068275731179249514391009560)
      pair_query0308.permutations pair_query0308.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0308 pair0308
        308 308 149 3 1 1 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0308 pair_query0308
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0010 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 4 50 50
        0 0 4 50 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0272 ordered_query3400
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 50 4 50
        149 3 1 1 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query0318 ordered_query0318
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 4 50 4
        149 3 8 8 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query3354 ordered_query3354
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 50 4 4
        0 0 50 4 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3400 ordered_query0272
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3354 (by decide +kernel))
  · exact scalar030_06

theorem coefficient_0308_0369 :
    rowColumnCheck integerGrams directData pair0308 369 = true := by
  apply row_decoded_column integerGrams directData pair0308 pair0369
    369 pair_query0369.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0308 pair0369
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0308 pair0369
      4 50 5 49 0
      0 0 0 0
      pair_query0308.permutations pair_query0369.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0308 pair0369
        308 369 149 3 1 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0308 pair_query0369
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0013 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 5 49 50
        8 1 1 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0273 ordered_query3333
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 49 5 50
        157 3 1 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0317 ordered_query0385
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 5 49 4
        157 3 10 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3355 ordered_query3287
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 49 5 4
        8 1 38 11 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3399 ordered_query0339
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1531 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0308_0429 :
    rowColumnCheck integerGrams directData pair0308 429 = true := by
  apply row_decoded_column integerGrams directData pair0308 pair0429
    429 pair_query0429.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0308 pair0429
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0308 pair0429
      4 50 6 48 0
      0 0 0 0
      pair_query0308.permutations pair_query0429.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0308 pair0429
        308 429 149 3 1 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0308 pair_query0429
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0012 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 6 48 50
        136 1 1 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0274 ordered_query3266
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 48 6 50
        29 3 1 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0316 ordered_query0452
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 6 48 4
        29 3 10 8 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3356 ordered_query3220
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 48 6 4
        136 1 38 11 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3398 ordered_query0406
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1531 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0308_0488 :
    rowColumnCheck integerGrams directData pair0308 488 = true := by
  apply row_decoded_column integerGrams directData pair0308 pair0488
    488 pair_query0488.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0308 pair0488
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + (418479029824156135495560900 + (664548466124866358826300510 + (664548466124866358826300510 + (-401370252770056874005651950)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0308 pair0488
      4 50 7 47 (-96808015249798829579142509970)
      418479029824156135495560900 664548466124866358826300510 664548466124866358826300510 (-401370252770056874005651950)
      pair_query0308.permutations pair_query0488.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0308 pair0488
        308 488 149 3 1 2 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0308 pair_query0488
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 7 47 50
        128 1 1 8 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query0275 ordered_query3199
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 47 7 50
        21 2 1 4 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0315 ordered_query0519
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 7 47 4
        21 2 13 10 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3357 ordered_query3153
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 47 7 4
        128 1 18 11 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query3397 ordered_query0473
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0731 (by decide +kernel))
  · exact scalar030_03

theorem coefficient_0308_0724 :
    rowColumnCheck integerGrams directData pair0308 724 = true := by
  apply row_decoded_column integerGrams directData pair0308 pair0724
    724 pair_query0724.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0308 pair0724
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0308 pair0724
      4 50 11 53 0
      0 0 0 0
      pair_query0308.permutations pair_query0724.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0308 pair0724
        308 724 149 3 1 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0308 pair_query0724
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0014 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 11 53 50
        192 2 24 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0279 ordered_query3601
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0687 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 4 53 11 50
        85 2 8 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0321 ordered_query0787
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 11 53 4
        85 2 13 19 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3361 ordered_query3555
        mixed_map085 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 53 11 4
        192 2 6 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3403 ordered_query0741
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0189 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
