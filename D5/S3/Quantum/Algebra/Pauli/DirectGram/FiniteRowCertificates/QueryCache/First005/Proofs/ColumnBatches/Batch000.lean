/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/ColumnBatches/Batch000.coefficient_0325_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries064Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Entries005Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Ordered005Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First021.Ordered021Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Entries024Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.MapsAndSupport027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Entries028Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.MapsAndSupport028
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Pairs028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Pairs028Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.MapsAndSupport029
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Pairs029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Ordered032Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First033.Ordered033Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Ordered034Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Entries035Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.Ordered035Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Entries036Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Entries047Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First053.Ordered053Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.Ordered054Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Entries058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.MapsAndSupport058
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Pairs058Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Entries059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.MapsAndSupport059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Ordered059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First059.Pairs059Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.Entries060Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0325_0000 :
    rowColumnCheck integerGrams directData pair0325 0 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair0000
      5 5 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query0325.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair0000
        325 0 0 0 5 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0335 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 0 0 5
        12 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query0335 ordered_query0005
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_0325_0067 :
    rowColumnCheck integerGrams directData pair0325 67 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair0067
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair0067
      5 5 1 1 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0325.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair0067
        325 67 0 0 5 1 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0336 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 1 1 5
        4 1 11 1 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0336 ordered_query0072
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0441 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0325_0133 :
    rowColumnCheck integerGrams directData pair0325 133 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair0133
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair0133
      5 5 2 2 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0325.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair0133
        325 133 0 0 5 2 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0337 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 2 2 5
        132 2 19 8 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0337 ordered_query0139
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0540 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0325_0198 :
    rowColumnCheck integerGrams directData pair0325 198 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair0198
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair0198
      5 5 3 3 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0325.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair0198
        325 198 0 0 5 3 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0338 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 3 3 5
        140 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0338 ordered_query0206
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0325_0262 :
    rowColumnCheck integerGrams directData pair0325 262 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair0262
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair0262
      5 5 4 4 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0325.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair0262
        325 262 0 0 5 4 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0339 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 4 5
        8 1 11 1 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0339 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0441 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0325_0325 :
    rowColumnCheck integerGrams directData pair0325 325 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair0325
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair0325
      5 5 5 5 128695636848020381690104523970
      38362529847845864109895476030
      pair_query0325.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair0325
        325 325 0 0 5 5 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0340 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 5 5
        0 0 5 5 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0340 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_0325_0387 :
    rowColumnCheck integerGrams directData pair0325 387 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair0387
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair0387
      5 5 6 6 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0325.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair0387
        325 387 0 0 5 6 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 6 5
        128 1 31 21 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query0341 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1261 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_0325_0448 :
    rowColumnCheck integerGrams directData pair0325 448 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair0448
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair0448
      5 5 7 7 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0325.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair0448
        325 448 0 0 5 7 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 7 5
        136 1 21 31 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query0342 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0871 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_0325_0508 :
    rowColumnCheck integerGrams directData pair0325 508 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair0508
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair0508
      5 5 8 8 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0325.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair0508
        325 508 0 0 5 8 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 8 8 5
        72 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0343 ordered_query0541
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0325_0567 :
    rowColumnCheck integerGrams directData pair0325 567 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair0567
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair0567
      5 5 9 9 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0325.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair0567
        325 567 0 0 5 9 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 9 9 5
        64 1 31 21 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query0344 ordered_query0608
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1261 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_0325_0625 :
    rowColumnCheck integerGrams directData pair0325 625 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair0625
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair0625
      5 5 10 10 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query0325.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair0625
        325 625 0 0 5 10 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 10 10 5
        192 2 27 22 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query0345 ordered_query0675
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0778 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_0325_0682 :
    rowColumnCheck integerGrams directData pair0325 682 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair0682
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair0682
      5 5 11 11 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query0325.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair0682
        325 682 0 0 5 11 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 11 11 5
        200 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query0346 ordered_query0742
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0325_0738 :
    rowColumnCheck integerGrams directData pair0325 738 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair0738
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair0738
      5 5 12 12 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0325.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair0738
        325 738 0 0 5 12 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 12 12 5
        76 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0347 ordered_query0809
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0325_0793 :
    rowColumnCheck integerGrams directData pair0325 793 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair0793
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair0793
      5 5 13 13 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0325.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair0793
        325 793 0 0 5 13 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 13 13 5
        68 1 21 31 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query0348 ordered_query0876
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0871 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_0325_0847 :
    rowColumnCheck integerGrams directData pair0325 847 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair0847
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair0847
      5 5 14 14 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query0325.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair0847
        325 847 0 0 5 14 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 14 14 5
        196 2 23 26 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query0349 ordered_query0943
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0670 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_0325_0900 :
    rowColumnCheck integerGrams directData pair0325 900 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair0900
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair0900
      5 5 15 15 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query0325.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair0900
        325 900 0 0 5 15 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 15 15 5
        204 2 22 27 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query0350 ordered_query1010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_0325_0952 :
    rowColumnCheck integerGrams directData pair0325 952 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair0952
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair0952
      5 5 16 16 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0325.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair0952
        325 952 0 0 5 16 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 16 16 5
        14 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0351 ordered_query1077
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0325_1003 :
    rowColumnCheck integerGrams directData pair0325 1003 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1003
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1003
      5 5 17 17 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0325.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1003
        325 1003 0 0 5 17 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 17 17 5
        6 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0352 ordered_query1144
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0325_1053 :
    rowColumnCheck integerGrams directData pair0325 1053 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1053
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1053
      5 5 18 18 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1053
        325 1053 0 0 5 18 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0353 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 18 18 5
        134 3 4 9 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0353 ordered_query1211
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0081 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_1102 :
    rowColumnCheck integerGrams directData pair0325 1102 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1102
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1102
      5 5 19 19 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1102
        325 1102 0 0 5 19 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 19 19 5
        142 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0354 ordered_query1278
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_1150 :
    rowColumnCheck integerGrams directData pair0325 1150 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1150
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1150
      5 5 20 20 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0325.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1150
        325 1150 0 0 5 20 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 20 20 5
        10 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0355 ordered_query1345
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0325_1197 :
    rowColumnCheck integerGrams directData pair0325 1197 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1197
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1197
      5 5 21 21 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1197
        325 1197 0 0 5 21 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 21 21 5
        74 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0356 ordered_query1412
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_1243 :
    rowColumnCheck integerGrams directData pair0325 1243 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1243
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1243
      5 5 22 22 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1243
        325 1243 0 0 5 22 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 22 22 5
        78 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0357 ordered_query1479
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_1288 :
    rowColumnCheck integerGrams directData pair0325 1288 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1288
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1288
      5 5 23 23 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0325.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1288
        325 1288 0 0 5 23 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 23 23 5
        46 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0358 ordered_query1546
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0325_1332 :
    rowColumnCheck integerGrams directData pair0325 1332 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1332
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1332
      5 5 24 24 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0325.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1332
        325 1332 0 0 5 24 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 24 24 5
        38 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0359 ordered_query1613
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0325_1375 :
    rowColumnCheck integerGrams directData pair0325 1375 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1375
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1375
      5 5 25 25 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1375
        325 1375 0 0 5 25 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 25 25 5
        166 3 4 9 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0360 ordered_query1680
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0081 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_1417 :
    rowColumnCheck integerGrams directData pair0325 1417 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1417
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1417
      5 5 26 26 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1417
        325 1417 0 0 5 26 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 26 26 5
        174 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0361 ordered_query1747
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_1458 :
    rowColumnCheck integerGrams directData pair0325 1458 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1458
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1458
      5 5 27 27 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0325.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1458
        325 1458 0 0 5 27 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0362 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 27 27 5
        42 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0362 ordered_query1814
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0325_1498 :
    rowColumnCheck integerGrams directData pair0325 1498 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1498
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1498
      5 5 28 28 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1498
        325 1498 0 0 5 28 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0363 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 28 28 5
        106 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0363 ordered_query1881
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_1537 :
    rowColumnCheck integerGrams directData pair0325 1537 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1537
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1537
      5 5 29 29 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1537
        325 1537 0 0 5 29 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0364 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 29 29 5
        110 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0364 ordered_query1948
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_1575 :
    rowColumnCheck integerGrams directData pair0325 1575 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1575
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1575
      5 5 30 30 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0325.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1575
        325 1575 0 0 5 30 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0365 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 30 30 5
        44 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0365 ordered_query2015
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0325_1612 :
    rowColumnCheck integerGrams directData pair0325 1612 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1612
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1612
      5 5 31 31 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0325.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1612
        325 1612 0 0 5 31 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0366 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 31 31 5
        36 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0366 ordered_query2082
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0325_1648 :
    rowColumnCheck integerGrams directData pair0325 1648 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1648
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1648
      5 5 32 32 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1648
        325 1648 0 0 5 32 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0367 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 32 32 5
        164 3 4 9 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0367 ordered_query2149
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0081 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_1683 :
    rowColumnCheck integerGrams directData pair0325 1683 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1683
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1683
      5 5 33 33 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1683
        325 1683 0 0 5 33 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0368 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 33 33 5
        172 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0368 ordered_query2216
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_1717 :
    rowColumnCheck integerGrams directData pair0325 1717 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1717
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1717
      5 5 34 34 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0325.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1717
        325 1717 0 0 5 34 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0369 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 34 34 5
        40 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0369 ordered_query2283
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0325_1750 :
    rowColumnCheck integerGrams directData pair0325 1750 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1750
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1750
      5 5 35 35 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1750
        325 1750 0 0 5 35 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0370 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 35 35 5
        104 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0370 ordered_query2350
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0325_1782 :
    rowColumnCheck integerGrams directData pair0325 1782 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1782
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1782
      5 5 36 36 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1782
        325 1782 0 0 5 36 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0371 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 36 36 5
        108 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0371 ordered_query2417
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_1813 :
    rowColumnCheck integerGrams directData pair0325 1813 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1813
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1813
      5 5 37 37 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0325.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1813
        325 1813 0 0 5 37 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0372 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 37 37 5
        13 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0372 ordered_query2484
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0325_1843 :
    rowColumnCheck integerGrams directData pair0325 1843 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1843
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1843
      5 5 38 38 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0325.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1843
        325 1843 0 0 5 38 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0373 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 38 38 5
        5 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0373 ordered_query2551
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0325_1872 :
    rowColumnCheck integerGrams directData pair0325 1872 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1872
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1872
      5 5 39 39 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1872
        325 1872 0 0 5 39 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0374 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 39 39 5
        133 3 4 9 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0374 ordered_query2618
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0081 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_1900 :
    rowColumnCheck integerGrams directData pair0325 1900 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1900
      5 5 40 40 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1900
        325 1900 0 0 5 40 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 40 40 5
        141 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0375 ordered_query2685
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_1927 :
    rowColumnCheck integerGrams directData pair0325 1927 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1927
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1927
      5 5 41 41 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0325.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1927
        325 1927 0 0 5 41 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0376 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 41 41 5
        9 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0376 ordered_query2752
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0325_1953 :
    rowColumnCheck integerGrams directData pair0325 1953 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1953
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1953
      5 5 42 42 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1953
        325 1953 0 0 5 42 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0377 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 42 42 5
        73 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0377 ordered_query2819
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_1978 :
    rowColumnCheck integerGrams directData pair0325 1978 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair1978
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair1978
      5 5 43 43 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair1978
        325 1978 0 0 5 43 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0378 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 43 43 5
        77 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0378 ordered_query2886
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_2002 :
    rowColumnCheck integerGrams directData pair0325 2002 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2002
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2002
      5 5 44 44 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0325.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2002
        325 2002 0 0 5 44 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0379 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 44 44 5
        15 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0379 ordered_query2953
        mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0325_2025 :
    rowColumnCheck integerGrams directData pair0325 2025 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2025
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2025
      5 5 45 45 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0325.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2025
        325 2025 0 0 5 45 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0380 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 45 45 5
        47 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0380 ordered_query3020
        mixed_map047 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0325_2047 :
    rowColumnCheck integerGrams directData pair0325 2047 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2047
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2047
      5 5 46 46 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0325.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2047
        325 2047 0 0 5 46 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0381 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 46 46 5
        45 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0381 ordered_query3087
        mixed_map045 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0325_2068 :
    rowColumnCheck integerGrams directData pair0325 2068 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2068
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2068
      5 5 47 47 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0325.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2068
        325 2068 0 0 5 47 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0382 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 47 47 5
        29 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0382 ordered_query3154
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0325_2088 :
    rowColumnCheck integerGrams directData pair0325 2088 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2088
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2088
      5 5 48 48 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0325.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2088
        325 2088 0 0 5 48 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0383 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 48 48 5
        21 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0383 ordered_query3221
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0325_2107 :
    rowColumnCheck integerGrams directData pair0325 2107 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2107
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2107
      5 5 49 49 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2107
        325 2107 0 0 5 49 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0384 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 49 49 5
        149 3 4 9 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0384 ordered_query3288
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0081 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_2125 :
    rowColumnCheck integerGrams directData pair0325 2125 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2125
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2125
      5 5 50 50 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2125
        325 2125 0 0 5 50 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0385 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 50 50 5
        157 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0385 ordered_query3355
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_2142 :
    rowColumnCheck integerGrams directData pair0325 2142 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2142
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2142
      5 5 51 51 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0325.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2142
        325 2142 0 0 5 51 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0386 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 51 51 5
        25 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0386 ordered_query3422
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0325_2158 :
    rowColumnCheck integerGrams directData pair0325 2158 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2158
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2158
      5 5 52 52 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2158
        325 2158 0 0 5 52 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0387 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 52 52 5
        89 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0387 ordered_query3489
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_2173 :
    rowColumnCheck integerGrams directData pair0325 2173 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2173
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2173
      5 5 53 53 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2173
        325 2173 0 0 5 53 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0388 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 53 53 5
        93 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0388 ordered_query3556
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_2187 :
    rowColumnCheck integerGrams directData pair0325 2187 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2187
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2187
      5 5 54 54 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0325.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2187
        325 2187 0 0 5 54 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0389 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 54 54 5
        31 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0389 ordered_query3623
        mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0325_2200 :
    rowColumnCheck integerGrams directData pair0325 2200 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2200
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2200
      5 5 55 55 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0325.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2200
        325 2200 0 0 5 55 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0390 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 55 55 5
        63 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0390 ordered_query3690
        mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0325_2212 :
    rowColumnCheck integerGrams directData pair0325 2212 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2212
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2212
      5 5 56 56 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0325.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2212
        325 2212 0 0 5 56 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0391 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 56 56 5
        61 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0391 ordered_query3757
        mixed_map061 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0325_2223 :
    rowColumnCheck integerGrams directData pair0325 2223 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2223
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2223
      5 5 57 57 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0325.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2223
        325 2223 0 0 5 57 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0392 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 57 57 5
        28 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0392 ordered_query3824
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0325_2233 :
    rowColumnCheck integerGrams directData pair0325 2233 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2233
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2233
      5 5 58 58 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0325.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2233
        325 2233 0 0 5 58 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0393 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 58 58 5
        20 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0393 ordered_query3891
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0325_2242 :
    rowColumnCheck integerGrams directData pair0325 2242 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2242
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2242
      5 5 59 59 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2242
        325 2242 0 0 5 59 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0394 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 59 59 5
        148 3 4 9 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0394 ordered_query3958
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0081 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0325_2250 :
    rowColumnCheck integerGrams directData pair0325 2250 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2250
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2250
      5 5 60 60 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2250
        325 2250 0 0 5 60 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0395 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 60 60 5
        156 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0395 ordered_query4025
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_2257 :
    rowColumnCheck integerGrams directData pair0325 2257 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2257
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2257
      5 5 61 61 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0325.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2257
        325 2257 0 0 5 61 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0396 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 61 61 5
        24 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0396 ordered_query4092
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0325_2263 :
    rowColumnCheck integerGrams directData pair0325 2263 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2263
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2263
      5 5 62 62 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2263
        325 2263 0 0 5 62 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0397 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 62 62 5
        88 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0397 ordered_query4159
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_2268 :
    rowColumnCheck integerGrams directData pair0325 2268 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2268
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2268
      5 5 63 63 234991000459037721666828060
      23630461384664711678333171940
      pair_query0325.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2268
        325 2268 0 0 5 63 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0398 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 63 63 5
        92 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0398 ordered_query4226
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0325_2272 :
    rowColumnCheck integerGrams directData pair0325 2272 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2272
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2272
      5 5 64 64 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0325.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2272
        325 2272 0 0 5 64 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0399 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 64 64 5
        30 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0399 ordered_query4293
        mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0325_2275 :
    rowColumnCheck integerGrams directData pair0325 2275 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2275
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2275
      5 5 65 65 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0325.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2275
        325 2275 0 0 5 65 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0400 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 65 65 5
        62 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0400 ordered_query4360
        mixed_map062 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0325_2277 :
    rowColumnCheck integerGrams directData pair0325 2277 = true := by
  apply row_decoded_column integerGrams directData pair0325 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0325 pair2277
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0325 pair2277
      5 5 66 66 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0325.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0325 pair2277
        325 2277 0 0 5 66 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0325 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0401 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 66 66 5
        60 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0401 ordered_query4427
        First066Data.first066_mixed_map060 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0326_0003 :
    rowColumnCheck integerGrams directData pair0326 3 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair0003
    3 pair_query0003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair0003
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair0003
      5 6 0 3 0
      0 0 0 0
      pair_query0326.permutations pair_query0003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair0003
        326 3 128 1 11 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query0003
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 0 3 6
        12 2 17 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0335 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 3 0 6
        140 2 18 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0338 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 3 5
        140 2 17 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0402 ordered_query0206
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 0 5
        12 2 18 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0405 ordered_query0005
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0326_0068 :
    rowColumnCheck integerGrams directData pair0326 68 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair0068
    68 pair_query0068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair0068
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair0068
      5 6 1 2 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0326.permutations pair_query0068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair0068
        326 68 128 1 11 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query0068
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 1 2 6
        4 1 11 2 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0336 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 2 1 6
        132 2 19 9 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0337 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 2 5
        132 2 18 8 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0403 ordered_query0139
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 1 5
        4 1 12 1 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0404 ordered_query0072
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0481 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0326_0265 :
    rowColumnCheck integerGrams directData pair0326 265 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair0265
    265 pair_query0265.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair0265
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair0265
      5 6 4 7 0
      0 0 0 0
      pair_query0326.permutations pair_query0265.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair0265
        326 265 128 1 11 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query0265
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 7 6
        8 1 11 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0339 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0471 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 4 6
        136 1 21 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0342 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0841 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 7 5
        136 1 11 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0471 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 4 5
        8 1 21 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0841 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0326_0326 :
    rowColumnCheck integerGrams directData pair0326 326 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair0326
    326 pair_query0326.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair0326
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair0326
      5 6 5 6 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query0326.permutations pair_query0326.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair0326
        326 326 128 1 11 11 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query0326
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 6 6
        0 0 5 6 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0341 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 5 6
        128 1 31 31 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query0341 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 6 5
        128 1 21 21 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0861 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 5 5
        0 0 6 5 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0407 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_0326_0511 :
    rowColumnCheck integerGrams directData pair0326 511 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair0511
    511 pair_query0511.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair0511
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair0511
      5 6 8 11 0
      0 0 0 0
      pair_query0326.permutations pair_query0511.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair0511
        326 511 128 1 11 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query0511
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 8 11 6
        72 2 25 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0343 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 11 8 6
        200 2 26 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0346 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 11 5
        200 2 25 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0410 ordered_query0742
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 8 5
        72 2 26 20 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0413 ordered_query0541
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0326_0568 :
    rowColumnCheck integerGrams directData pair0326 568 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair0568
    568 pair_query0568.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair0568
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair0568
      5 6 9 10 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query0326.permutations pair_query0568.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair0568
        326 568 128 1 11 12 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query0568
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 9 10 6
        64 1 31 22 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0344 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1262 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 10 9 6
        192 2 27 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0345 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 10 5
        192 2 26 22 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0411 ordered_query0675
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 9 5
        64 1 32 21 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query0608
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1301 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_0326_0741 :
    rowColumnCheck integerGrams directData pair0326 741 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair0741
    741 pair_query0741.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair0741
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair0741
      5 6 12 15 0
      0 0 0 0
      pair_query0326.permutations pair_query0741.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair0741
        326 741 128 1 11 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query0741
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 12 15 6
        76 2 21 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0347 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 15 12 6
        204 2 22 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0350 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 15 5
        204 2 21 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0414 ordered_query1010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 12 5
        76 2 22 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0417 ordered_query0809
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0326_0794 :
    rowColumnCheck integerGrams directData pair0326 794 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair0794
    794 pair_query0794.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair0794
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair0794
      5 6 13 14 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query0326.permutations pair_query0794.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair0794
        326 794 128 1 11 13 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query0794
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 13 14 6
        68 1 21 32 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0348 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0872 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 14 13 6
        196 2 23 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0349 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 14 5
        196 2 22 26 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0415 ordered_query0943
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 13 5
        68 1 22 31 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query0876
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0911 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_0326_0955 :
    rowColumnCheck integerGrams directData pair0326 955 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair0955
    955 pair_query0955.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair0955
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair0955
      5 6 16 19 0
      0 0 0 0
      pair_query0326.permutations pair_query0955.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair0955
        326 955 128 1 11 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query0955
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 16 19 6
        14 3 2 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0351 ordered_query1279
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 19 16 6
        142 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0354 ordered_query1078
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 16 19 5
        142 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0418 ordered_query1278
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 19 16 5
        14 3 3 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0421 ordered_query1077
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0326_1004 :
    rowColumnCheck integerGrams directData pair0326 1004 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair1004
    1004 pair_query1004.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair1004
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair1004
      5 6 17 18 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0326.permutations pair_query1004.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair1004
        326 1004 128 1 11 14 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query1004
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 17 18 6
        6 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0352 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 18 17 6
        134 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0353 ordered_query1145
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 17 18 5
        134 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0419 ordered_query1211
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 17 5
        6 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0420 ordered_query1144
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0326_1291 :
    rowColumnCheck integerGrams directData pair0326 1291 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair1291
    1291 pair_query1291.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair1291
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair1291
      5 6 23 26 0
      0 0 0 0
      pair_query0326.permutations pair_query1291.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair1291
        326 1291 128 1 11 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query1291
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 23 26 6
        46 3 2 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0358 ordered_query1748
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 26 23 6
        174 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0361 ordered_query1547
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 23 26 5
        174 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0425 ordered_query1747
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 26 23 5
        46 3 3 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0428 ordered_query1546
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0326_1333 :
    rowColumnCheck integerGrams directData pair0326 1333 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair1333
    1333 pair_query1333.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair1333
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair1333
      5 6 24 25 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0326.permutations pair_query1333.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair1333
        326 1333 128 1 11 15 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query1333
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 24 25 6
        38 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0359 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 25 24 6
        166 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0360 ordered_query1614
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 24 25 5
        166 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0426 ordered_query1680
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 24 5
        38 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0427 ordered_query1613
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0326_1578 :
    rowColumnCheck integerGrams directData pair0326 1578 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair1578
    1578 pair_query1578.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair1578
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair1578
      5 6 30 33 0
      0 0 0 0
      pair_query0326.permutations pair_query1578.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair1578
        326 1578 128 1 11 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query1578
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 30 33 6
        44 3 2 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0365 ordered_query2217
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 33 30 6
        172 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0368 ordered_query2016
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 30 33 5
        172 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0432 ordered_query2216
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 33 30 5
        44 3 3 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0435 ordered_query2015
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0326_1613 :
    rowColumnCheck integerGrams directData pair0326 1613 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair1613
    1613 pair_query1613.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair1613
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair1613
      5 6 31 32 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0326.permutations pair_query1613.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair1613
        326 1613 128 1 11 16 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query1613
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 31 32 6
        36 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0366 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 32 31 6
        164 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0367 ordered_query2083
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 31 32 5
        164 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0433 ordered_query2149
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 31 5
        36 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0434 ordered_query2082
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0326_1816 :
    rowColumnCheck integerGrams directData pair0326 1816 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair1816
    1816 pair_query1816.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair1816
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair1816
      5 6 37 40 0
      0 0 0 0
      pair_query0326.permutations pair_query1816.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair1816
        326 1816 128 1 11 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query1816
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 37 40 6
        13 3 2 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0372 ordered_query2686
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 40 37 6
        141 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0375 ordered_query2485
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 37 40 5
        141 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0439 ordered_query2685
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 40 37 5
        13 3 3 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0442 ordered_query2484
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0326_1844 :
    rowColumnCheck integerGrams directData pair0326 1844 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair1844
    1844 pair_query1844.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair1844
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair1844
      5 6 38 39 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0326.permutations pair_query1844.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair1844
        326 1844 128 1 11 17 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query1844
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 38 39 6
        5 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0373 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 39 38 6
        133 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0374 ordered_query2552
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 38 39 5
        133 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0440 ordered_query2618
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 38 5
        5 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0441 ordered_query2551
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0326_2071 :
    rowColumnCheck integerGrams directData pair0326 2071 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair2071
    2071 pair_query2071.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair2071
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair2071
      5 6 47 50 0
      0 0 0 0
      pair_query0326.permutations pair_query2071.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair2071
        326 2071 128 1 11 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query2071
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 47 50 6
        29 3 2 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0382 ordered_query3356
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 50 47 6
        157 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0385 ordered_query3155
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 47 50 5
        157 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0449 ordered_query3355
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 50 47 5
        29 3 3 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0452 ordered_query3154
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0326_2089 :
    rowColumnCheck integerGrams directData pair0326 2089 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair2089
    2089 pair_query2089.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair2089
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair2089
      5 6 48 49 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0326.permutations pair_query2089.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair2089
        326 2089 128 1 11 18 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query2089
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 48 49 6
        21 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0383 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 49 48 6
        149 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0384 ordered_query3222
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 48 49 5
        149 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0450 ordered_query3288
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 48 5
        21 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0451 ordered_query3221
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0326_2226 :
    rowColumnCheck integerGrams directData pair0326 2226 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair2226
    2226 pair_query2226.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair2226
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair2226
      5 6 57 60 0
      0 0 0 0
      pair_query0326.permutations pair_query2226.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair2226
        326 2226 128 1 11 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query2226
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 57 60 6
        28 3 2 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0392 ordered_query4026
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 60 57 6
        156 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0395 ordered_query3825
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 57 60 5
        156 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0459 ordered_query4025
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 60 57 5
        28 3 3 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0462 ordered_query3824
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0326_2234 :
    rowColumnCheck integerGrams directData pair0326 2234 = true := by
  apply row_decoded_column integerGrams directData pair0326 pair2234
    2234 pair_query2234.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0326 pair2234
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0326 pair2234
      5 6 58 59 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0326.permutations pair_query2234.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0326 pair2234
        326 2234 128 1 11 19 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0326 pair_query2234
        holo_map128 holo_dim1 holo_nums1
        entry_holo1_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 58 59 6
        20 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0393 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 59 58 6
        148 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0394 ordered_query3892
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 58 59 5
        148 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0460 ordered_query3958
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 58 5
        20 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0461 ordered_query3891
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0327_0002 :
    rowColumnCheck integerGrams directData pair0327 2 = true := by
  apply row_decoded_column integerGrams directData pair0327 pair0002
    2 pair_query0002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair0002
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0327 pair0002
      5 7 0 2 0
      0 0 0 0
      pair_query0327.permutations pair_query0002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0327 pair0002
        327 2 136 1 11 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0327 pair_query0002
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 0 2 7
        12 2 17 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0335 ordered_query0141
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 2 0 7
        132 2 19 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0337 ordered_query0007
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 0 2 5
        132 2 17 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0469 ordered_query0139
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 2 0 5
        12 2 19 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0471 ordered_query0005
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0327_0069 :
    rowColumnCheck integerGrams directData pair0327 69 = true := by
  apply row_decoded_column integerGrams directData pair0327 pair0069
    69 pair_query0069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair0069
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0327 pair0069
      5 7 1 3 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0327.permutations pair_query0069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0327 pair0069
        327 69 136 1 11 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0327 pair_query0069
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 1 3 7
        4 1 11 3 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0336 ordered_query0208
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 3 1 7
        140 2 18 8 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0338 ordered_query0074
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 1 3 5
        140 2 19 9 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0470 ordered_query0206
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 3 1 5
        4 1 13 1 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0472 ordered_query0072
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0521 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0327_0264 :
    rowColumnCheck integerGrams directData pair0327 264 = true := by
  apply row_decoded_column integerGrams directData pair0327 pair0264
    264 pair_query0264.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair0264
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0327 pair0264
      5 7 4 6 0
      0 0 0 0
      pair_query0327.permutations pair_query0264.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0327 pair0264
        327 264 136 1 11 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0327 pair_query0264
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 6 7
        8 1 11 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0339 ordered_query0409
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0461 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 4 7
        128 1 31 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0341 ordered_query0275
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 4 6 5
        128 1 11 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0473 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0461 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 6 4 5
        8 1 31 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0475 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1241 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0327_0327 :
    rowColumnCheck integerGrams directData pair0327 327 = true := by
  apply row_decoded_column integerGrams directData pair0327 pair0327
    327 pair_query0327.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair0327
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0327 pair0327
      5 7 5 7 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query0327.permutations pair_query0327.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0327 pair0327
        327 327 136 1 11 11 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query0327 pair_query0327
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 7 7
        0 0 5 7 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query0476
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0342 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 5 7
        136 1 21 21 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query0342 ordered_query0342
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0861 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 5 7 5
        136 1 31 31 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query0474 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 7 5 5
        0 0 7 5 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query0476 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0474 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_0327_0510 :
    rowColumnCheck integerGrams directData pair0327 510 = true := by
  apply row_decoded_column integerGrams directData pair0327 pair0510
    510 pair_query0510.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair0510
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0327 pair0510
      5 7 8 10 0
      0 0 0 0
      pair_query0327.permutations pair_query0510.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0327 pair0510
        327 510 136 1 11 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0327 pair_query0510
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 8 10 7
        72 2 25 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0343 ordered_query0677
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 10 8 7
        192 2 27 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0345 ordered_query0543
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0776 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 8 10 5
        192 2 25 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0477 ordered_query0675
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 10 8 5
        72 2 27 20 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0479 ordered_query0541
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0776 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0327_0569 :
    rowColumnCheck integerGrams directData pair0327 569 = true := by
  apply row_decoded_column integerGrams directData pair0327 pair0569
    569 pair_query0569.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair0569
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0327 pair0569
      5 7 9 11 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query0327.permutations pair_query0569.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0327 pair0569
        327 569 136 1 11 12 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query0327 pair_query0569
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 9 11 7
        64 1 31 23 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0344 ordered_query0744
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 11 9 7
        200 2 26 22 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0346 ordered_query0610
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 9 11 5
        200 2 27 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0478 ordered_query0742
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 11 9 5
        64 1 33 21 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0480 ordered_query0608
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1341 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_0327_0740 :
    rowColumnCheck integerGrams directData pair0327 740 = true := by
  apply row_decoded_column integerGrams directData pair0327 pair0740
    740 pair_query0740.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair0740
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0327 pair0740
      5 7 12 14 0
      0 0 0 0
      pair_query0327.permutations pair_query0740.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0327 pair0740
        327 740 136 1 11 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0327 pair_query0740
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 12 14 7
        76 2 21 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0347 ordered_query0945
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 14 12 7
        196 2 23 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0349 ordered_query0811
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 12 14 5
        196 2 21 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0481 ordered_query0943
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 14 12 5
        76 2 23 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0483 ordered_query0809
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0327_0795 :
    rowColumnCheck integerGrams directData pair0327 795 = true := by
  apply row_decoded_column integerGrams directData pair0327 pair0795
    795 pair_query0795.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair0795
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0327 pair0795
      5 7 13 15 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query0327.permutations pair_query0795.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0327 pair0795
        327 795 136 1 11 13 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query0327 pair_query0795
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 13 15 7
        68 1 21 33 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0348 ordered_query1012
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0873 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 15 13 7
        204 2 22 26 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0350 ordered_query0878
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 13 15 5
        204 2 23 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0482 ordered_query1010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 15 13 5
        68 1 23 31 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0484 ordered_query0876
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0951 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_0327_0954 :
    rowColumnCheck integerGrams directData pair0327 954 = true := by
  apply row_decoded_column integerGrams directData pair0327 pair0954
    954 pair_query0954.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair0954
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0327 pair0954
      5 7 16 18 0
      0 0 0 0
      pair_query0327.permutations pair_query0954.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0327 pair0954
        327 954 136 1 11 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0327 pair_query0954
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 16 18 7
        14 3 2 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0351 ordered_query1213
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 18 16 7
        134 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0353 ordered_query1079
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 16 18 5
        134 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0485 ordered_query1211
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 18 16 5
        14 3 4 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0487 ordered_query1077
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0327_1005 :
    rowColumnCheck integerGrams directData pair0327 1005 = true := by
  apply row_decoded_column integerGrams directData pair0327 pair1005
    1005 pair_query1005.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair1005
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0327 pair1005
      5 7 17 19 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0327.permutations pair_query1005.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0327 pair1005
        327 1005 136 1 11 14 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0327 pair_query1005
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 17 19 7
        6 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0352 ordered_query1280
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 19 17 7
        142 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0354 ordered_query1146
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 17 19 5
        142 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0486 ordered_query1278
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 19 17 5
        6 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0488 ordered_query1144
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0327_1290 :
    rowColumnCheck integerGrams directData pair0327 1290 = true := by
  apply row_decoded_column integerGrams directData pair0327 pair1290
    1290 pair_query1290.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair1290
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0327 pair1290
      5 7 23 25 0
      0 0 0 0
      pair_query0327.permutations pair_query1290.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0327 pair1290
        327 1290 136 1 11 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0327 pair_query1290
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 23 25 7
        46 3 2 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0358 ordered_query1682
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 25 23 7
        166 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0360 ordered_query1548
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 23 25 5
        166 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0492 ordered_query1680
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 25 23 5
        46 3 4 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0494 ordered_query1546
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0327_1334 :
    rowColumnCheck integerGrams directData pair0327 1334 = true := by
  apply row_decoded_column integerGrams directData pair0327 pair1334
    1334 pair_query1334.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair1334
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0327 pair1334
      5 7 24 26 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0327.permutations pair_query1334.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0327 pair1334
        327 1334 136 1 11 15 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0327 pair_query1334
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 24 26 7
        38 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0359 ordered_query1749
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 26 24 7
        174 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0361 ordered_query1615
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 24 26 5
        174 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0493 ordered_query1747
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 26 24 5
        38 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0495 ordered_query1613
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0327_1577 :
    rowColumnCheck integerGrams directData pair0327 1577 = true := by
  apply row_decoded_column integerGrams directData pair0327 pair1577
    1577 pair_query1577.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair1577
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0327 pair1577
      5 7 30 32 0
      0 0 0 0
      pair_query0327.permutations pair_query1577.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0327 pair1577
        327 1577 136 1 11 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0327 pair_query1577
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 30 32 7
        44 3 2 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0365 ordered_query2151
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 32 30 7
        164 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0367 ordered_query2017
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 30 32 5
        164 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0499 ordered_query2149
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 32 30 5
        44 3 4 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0501 ordered_query2015
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0327_1614 :
    rowColumnCheck integerGrams directData pair0327 1614 = true := by
  apply row_decoded_column integerGrams directData pair0327 pair1614
    1614 pair_query1614.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair1614
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0327 pair1614
      5 7 31 33 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0327.permutations pair_query1614.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0327 pair1614
        327 1614 136 1 11 16 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0327 pair_query1614
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 31 33 7
        36 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0366 ordered_query2218
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 33 31 7
        172 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0368 ordered_query2084
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 31 33 5
        172 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0500 ordered_query2216
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 33 31 5
        36 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0502 ordered_query2082
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0327_1815 :
    rowColumnCheck integerGrams directData pair0327 1815 = true := by
  apply row_decoded_column integerGrams directData pair0327 pair1815
    1815 pair_query1815.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair1815
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0327 pair1815
      5 7 37 39 0
      0 0 0 0
      pair_query0327.permutations pair_query1815.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0327 pair1815
        327 1815 136 1 11 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0327 pair_query1815
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 37 39 7
        13 3 2 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0372 ordered_query2620
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 39 37 7
        133 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0374 ordered_query2486
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 37 39 5
        133 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0506 ordered_query2618
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 39 37 5
        13 3 4 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0508 ordered_query2484
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0327_1845 :
    rowColumnCheck integerGrams directData pair0327 1845 = true := by
  apply row_decoded_column integerGrams directData pair0327 pair1845
    1845 pair_query1845.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair1845
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0327 pair1845
      5 7 38 40 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0327.permutations pair_query1845.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0327 pair1845
        327 1845 136 1 11 17 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0327 pair_query1845
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 38 40 7
        5 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0373 ordered_query2687
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 40 38 7
        141 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0375 ordered_query2553
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 38 40 5
        141 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0507 ordered_query2685
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 40 38 5
        5 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0509 ordered_query2551
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0327_2070 :
    rowColumnCheck integerGrams directData pair0327 2070 = true := by
  apply row_decoded_column integerGrams directData pair0327 pair2070
    2070 pair_query2070.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair2070
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0327 pair2070
      5 7 47 49 0
      0 0 0 0
      pair_query0327.permutations pair_query2070.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0327 pair2070
        327 2070 136 1 11 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0327 pair_query2070
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 47 49 7
        29 3 2 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0382 ordered_query3290
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 49 47 7
        149 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0384 ordered_query3156
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 47 49 5
        149 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0516 ordered_query3288
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 49 47 5
        29 3 4 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0518 ordered_query3154
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0327_2090 :
    rowColumnCheck integerGrams directData pair0327 2090 = true := by
  apply row_decoded_column integerGrams directData pair0327 pair2090
    2090 pair_query2090.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair2090
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0327 pair2090
      5 7 48 50 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0327.permutations pair_query2090.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0327 pair2090
        327 2090 136 1 11 18 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0327 pair_query2090
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 48 50 7
        21 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0383 ordered_query3357
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 50 48 7
        157 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0385 ordered_query3223
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 48 50 5
        157 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0517 ordered_query3355
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 50 48 5
        21 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0519 ordered_query3221
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0327_2225 :
    rowColumnCheck integerGrams directData pair0327 2225 = true := by
  apply row_decoded_column integerGrams directData pair0327 pair2225
    2225 pair_query2225.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair2225
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0327 pair2225
      5 7 57 59 0
      0 0 0 0
      pair_query0327.permutations pair_query2225.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0327 pair2225
        327 2225 136 1 11 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0327 pair_query2225
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 57 59 7
        28 3 2 9 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0392 ordered_query3960
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 59 57 7
        148 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0394 ordered_query3826
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 57 59 5
        148 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0526 ordered_query3958
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 59 57 5
        28 3 4 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0528 ordered_query3824
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0327_2235 :
    rowColumnCheck integerGrams directData pair0327 2235 = true := by
  apply row_decoded_column integerGrams directData pair0327 pair2235
    2235 pair_query2235.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0327 pair2235
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0327 pair2235
      5 7 58 60 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0327.permutations pair_query2235.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0327 pair2235
        327 2235 136 1 11 19 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0327 pair_query2235
        holo_map136 holo_dim1 holo_nums1
        entry_holo1_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 58 60 7
        20 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0393 ordered_query4027
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 60 58 7
        156 3 3 9 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0395 ordered_query3893
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 58 60 5
        156 3 4 10 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0527 ordered_query4025
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 60 58 5
        20 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0529 ordered_query3891
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0328_0013 :
    rowColumnCheck integerGrams directData pair0328 13 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair0013
    13 pair_query0013.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair0013
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair0013
      5 8 0 13 0
      0 0 0 0
      pair_query0328.permutations pair_query0013.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair0013
        328 13 72 2 10 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query0013
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 0 13 8
        12 2 17 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0335 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 13 0 8
        68 1 21 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0348 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0840 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 13 5
        68 1 10 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0536 ordered_query0876
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0431 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 0 5
        12 2 20 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0549 ordered_query0005
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0328_0078 :
    rowColumnCheck integerGrams directData pair0328 78 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair0078
    78 pair_query0078.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair0078
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair0078
      5 8 1 12 0
      0 0 0 0
      pair_query0328.permutations pair_query0078.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair0078
        328 78 72 2 10 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query0078
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 1 12 8
        4 1 11 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0336 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0470 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 12 1 8
        76 2 21 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0347 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 12 5
        76 2 10 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0537 ordered_query0809
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 1 5
        4 1 20 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0548 ordered_query0072
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0801 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0328_0146 :
    rowColumnCheck integerGrams directData pair0328 146 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair0146
    146 pair_query0146.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair0146
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair0146
      5 8 2 15 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query0328.permutations pair_query0146.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair0146
        328 146 72 2 10 8 14
        (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query0146
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 2 15 8
        132 2 19 25 28
        (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query0337 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0557 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 15 2 8
        204 2 22 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0350 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 15 5
        204 2 10 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0538 ordered_query1010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 2 5
        132 2 20 8 28
        1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0551 ordered_query0139
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0568 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_0328_0209 :
    rowColumnCheck integerGrams directData pair0328 209 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair0209
    209 pair_query0209.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair0209
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair0209
      5 8 3 14 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query0328.permutations pair_query0209.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair0209
        328 209 72 2 10 9 14
        (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query0209
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 3 14 8
        140 2 18 25 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query0338 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 14 3 8
        196 2 23 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0349 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0645 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 14 5
        196 2 10 26 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0539 ordered_query0943
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 3 5
        140 2 20 9 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0550 ordered_query0206
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_0328_0267 :
    rowColumnCheck integerGrams directData pair0328 267 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair0267
    267 pair_query0267.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair0267
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair0267
      5 8 4 9 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query0328.permutations pair_query0267.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair0267
        328 267 72 2 10 11 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query0267
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 9 8
        8 1 11 12 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query0339 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0452 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 9 4 8
        64 1 31 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0344 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1270 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 9 5
        64 1 20 21 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0540 ordered_query0608
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0821 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 4 5
        8 1 2 1 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0081 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_0328_0328 :
    rowColumnCheck integerGrams directData pair0328 328 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair0328
    328 pair_query0328.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair0328
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair0328
      5 8 5 8 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query0328.permutations pair_query0328.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair0328
        328 328 72 2 10 10 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query0328
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 8 8
        0 0 5 8 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0340 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0343 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 8 5 8
        72 2 25 25 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query0343 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 8 5
        72 2 20 20 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0541 ordered_query0541
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 5 5
        0 0 8 5 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0541 (by decide +kernel))
  · exact scalar056_14

theorem coefficient_0328_0392 :
    rowColumnCheck integerGrams directData pair0328 392 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair0392
    392 pair_query0392.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair0392
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair0392
      5 8 6 11 0
      0 0 0 0
      pair_query0328.permutations pair_query0392.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair0392
        328 392 72 2 10 13 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query0392
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 11 8
        128 1 31 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0341 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 11 6 8
        200 2 26 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0346 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 11 5
        200 2 20 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0542 ordered_query0742
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 6 5
        128 1 2 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0101 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0328_0451 :
    rowColumnCheck integerGrams directData pair0328 451 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair0451
    451 pair_query0451.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair0451
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair0451
      5 8 7 10 0
      0 0 0 0
      pair_query0328.permutations pair_query0451.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair0451
        328 451 72 2 10 12 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query0451
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 10 8
        136 1 21 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0342 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0852 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 10 7 8
        192 2 27 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0345 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0781 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 10 5
        192 2 20 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0543 ordered_query0675
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0582 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 7 5
        136 1 2 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0111 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0328_1008 :
    rowColumnCheck integerGrams directData pair0328 1008 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair1008
    1008 pair_query1008.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair1008
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair1008
      5 8 17 22 0
      0 0 0 0
      pair_query0328.permutations pair_query1008.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair1008
        328 1008 72 2 10 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query1008
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 17 22 8
        6 2 2 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0352 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 22 17 8
        78 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0357 ordered_query1147
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 17 22 5
        78 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0553 ordered_query1479
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 17 5
        6 2 8 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0558 ordered_query1144
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0328_1337 :
    rowColumnCheck integerGrams directData pair0328 1337 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair1337
    1337 pair_query1337.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair1337
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair1337
      5 8 24 29 0
      0 0 0 0
      pair_query0328.permutations pair_query1337.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair1337
        328 1337 72 2 10 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query1337
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 24 29 8
        38 2 2 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0359 ordered_query1951
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 29 24 8
        110 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0364 ordered_query1616
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 24 29 5
        110 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0560 ordered_query1948
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 29 24 5
        38 2 8 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0565 ordered_query1613
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0328_1617 :
    rowColumnCheck integerGrams directData pair0328 1617 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair1617
    1617 pair_query1617.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair1617
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair1617
      5 8 31 36 0
      0 0 0 0
      pair_query0328.permutations pair_query1617.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair1617
        328 1617 72 2 10 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query1617
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 31 36 8
        36 2 2 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0366 ordered_query2420
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 36 31 8
        108 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0371 ordered_query2085
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 31 36 5
        108 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0567 ordered_query2417
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 36 31 5
        36 2 8 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0572 ordered_query2082
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0328_1848 :
    rowColumnCheck integerGrams directData pair0328 1848 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair1848
    1848 pair_query1848.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair1848
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair1848
      5 8 38 43 0
      0 0 0 0
      pair_query0328.permutations pair_query1848.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair1848
        328 1848 72 2 10 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query1848
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 38 43 8
        5 2 2 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0373 ordered_query2889
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 43 38 8
        77 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0378 ordered_query2554
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 38 43 5
        77 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0574 ordered_query2886
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 43 38 5
        5 2 8 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0579 ordered_query2551
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0328_2093 :
    rowColumnCheck integerGrams directData pair0328 2093 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair2093
    2093 pair_query2093.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair2093
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair2093
      5 8 48 53 0
      0 0 0 0
      pair_query0328.permutations pair_query2093.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair2093
        328 2093 72 2 10 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query2093
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 48 53 8
        21 2 2 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0383 ordered_query3559
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 53 48 8
        93 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0388 ordered_query3224
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 48 53 5
        93 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0584 ordered_query3556
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 53 48 5
        21 2 8 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0589 ordered_query3221
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0328_2238 :
    rowColumnCheck integerGrams directData pair0328 2238 = true := by
  apply row_decoded_column integerGrams directData pair0328 pair2238
    2238 pair_query2238.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0328 pair2238
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0328 pair2238
      5 8 58 63 0
      0 0 0 0
      pair_query0328.permutations pair_query2238.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0328 pair2238
        328 2238 72 2 10 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0328 pair_query2238
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 58 63 8
        20 2 2 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0393 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 63 58 8
        92 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0398 ordered_query3894
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 58 63 5
        92 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0594 ordered_query4226
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 58 5
        20 2 8 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0599 ordered_query3891
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0235 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0329_0012 :
    rowColumnCheck integerGrams directData pair0329 12 = true := by
  apply row_decoded_column integerGrams directData pair0329 pair0012
    12 pair_query0012.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair0012
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0329 pair0012
      5 9 0 12 0
      0 0 0 0
      pair_query0329.permutations pair_query0012.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0329 pair0012
        329 12 64 1 11 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0329 pair_query0012
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 0 12 9
        12 2 17 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0335 ordered_query0813
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 12 0 9
        76 2 21 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0347 ordered_query0009
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0588 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 0 12 5
        76 2 17 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0603 ordered_query0809
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 12 0 5
        12 2 21 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0615 ordered_query0005
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0588 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0329_0079 :
    rowColumnCheck integerGrams directData pair0329 79 = true := by
  apply row_decoded_column integerGrams directData pair0329 pair0079
    79 pair_query0079.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair0079
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0329 pair0079
      5 9 1 13 0
      0 0 0 0
      pair_query0329.permutations pair_query0079.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0329 pair0079
        329 79 64 1 11 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0329 pair_query0079
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 1 13 9
        4 1 11 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0336 ordered_query0880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0471 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 13 1 9
        68 1 21 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0348 ordered_query0076
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0841 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 1 13 5
        68 1 11 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0604 ordered_query0876
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0471 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 13 1 5
        4 1 21 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0616 ordered_query0072
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0841 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0329_0145 :
    rowColumnCheck integerGrams directData pair0329 145 = true := by
  apply row_decoded_column integerGrams directData pair0329 pair0145
    145 pair_query0145.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair0145
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0329 pair0145
      5 9 2 14 0
      0 0 0 0
      pair_query0329.permutations pair_query0145.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0329 pair0145
        329 145 64 1 11 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0329 pair_query0145
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 2 14 9
        132 2 19 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0337 ordered_query0947
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 14 2 9
        196 2 23 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0349 ordered_query0143
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0652 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 2 14 5
        196 2 19 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0605 ordered_query0943
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0558 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 14 2 5
        132 2 23 8 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0617 ordered_query0139
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0652 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0329_0210 :
    rowColumnCheck integerGrams directData pair0329 210 = true := by
  apply row_decoded_column integerGrams directData pair0329 pair0210
    210 pair_query0210.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair0210
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0329 pair0210
      5 9 3 15 0
      0 0 0 0
      pair_query0329.permutations pair_query0210.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0329 pair0210
        329 210 64 1 11 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0329 pair_query0210
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 3 15 9
        140 2 18 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0338 ordered_query1014
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 15 3 9
        204 2 22 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0350 ordered_query0210
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 3 15 5
        204 2 18 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0606 ordered_query1010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 15 3 5
        140 2 22 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0618 ordered_query0206
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0329_0266 :
    rowColumnCheck integerGrams directData pair0329 266 = true := by
  apply row_decoded_column integerGrams directData pair0329 pair0266
    266 pair_query0266.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair0266
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0329 pair0266
      5 9 4 8 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0329.permutations pair_query0266.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0329 pair0266
        329 266 64 1 11 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0329 pair_query0266
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 8 9
        8 1 11 2 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0339 ordered_query0545
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 8 4 9
        72 2 25 24 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0343 ordered_query0277
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 4 8 5
        72 2 21 20 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0607 ordered_query0541
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 8 4 5
        8 1 12 1 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0611 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0481 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0329_0329 :
    rowColumnCheck integerGrams directData pair0329 329 = true := by
  apply row_decoded_column integerGrams directData pair0329 pair0329
    329 pair_query0329.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair0329
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0329 pair0329
      5 9 5 9 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query0329.permutations pair_query0329.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0329 pair0329
        329 329 64 1 11 11 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query0329 pair_query0329
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 9 9
        0 0 5 9 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query0612
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0344 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 9 5 9
        64 1 31 31 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query0344 ordered_query0344
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 5 9 5
        64 1 21 21 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query0608 ordered_query0608
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0861 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 9 5 5
        0 0 9 5 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query0612 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0608 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_0329_0391 :
    rowColumnCheck integerGrams directData pair0329 391 = true := by
  apply row_decoded_column integerGrams directData pair0329 pair0391
    391 pair_query0391.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair0391
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0329 pair0391
      5 9 6 10 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query0329.permutations pair_query0391.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0329 pair0391
        329 391 64 1 11 12 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query0329 pair_query0391
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 10 9
        128 1 31 22 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0341 ordered_query0679
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1262 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 10 6 9
        192 2 27 26 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0345 ordered_query0411
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0782 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 6 10 5
        192 2 23 22 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0609 ordered_query0675
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0666 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 10 6 5
        128 1 32 21 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0613 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1301 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_0329_0452 :
    rowColumnCheck integerGrams directData pair0329 452 = true := by
  apply row_decoded_column integerGrams directData pair0329 pair0452
    452 pair_query0452.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair0452
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0329 pair0452
      5 9 7 11 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query0329.permutations pair_query0452.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0329 pair0452
        329 452 64 1 11 13 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query0329 pair_query0452
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 11 9
        136 1 21 32 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0342 ordered_query0746
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0872 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 11 7 9
        200 2 26 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0346 ordered_query0478
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 7 11 5
        200 2 22 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0610 ordered_query0742
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 11 7 5
        136 1 22 31 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0614 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0911 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_0329_0958 :
    rowColumnCheck integerGrams directData pair0329 958 = true := by
  apply row_decoded_column integerGrams directData pair0329 pair0958
    958 pair_query0958.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair0958
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0329 pair0958
      5 9 16 22 0
      0 0 0 0
      pair_query0329.permutations pair_query0958.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0329 pair0958
        329 958 64 1 11 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0329 pair_query0958
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 16 22 9
        14 3 2 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0351 ordered_query1483
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 22 16 9
        78 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0357 ordered_query1081
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 16 22 5
        78 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0619 ordered_query1479
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 22 16 5
        14 3 5 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0625 ordered_query1077
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0329_1151 :
    rowColumnCheck integerGrams directData pair0329 1151 = true := by
  apply row_decoded_column integerGrams directData pair0329 pair1151
    1151 pair_query1151.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair1151
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0329 pair1151
      5 9 20 21 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0329.permutations pair_query1151.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0329 pair1151
        329 1151 64 1 11 14 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0329 pair_query1151
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 20 21 9
        10 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0355 ordered_query1416
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 21 20 9
        74 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0356 ordered_query1349
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 20 21 5
        74 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0623 ordered_query1412
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 21 20 5
        10 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0624 ordered_query1345
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0329_1294 :
    rowColumnCheck integerGrams directData pair0329 1294 = true := by
  apply row_decoded_column integerGrams directData pair0329 pair1294
    1294 pair_query1294.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair1294
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0329 pair1294
      5 9 23 29 0
      0 0 0 0
      pair_query0329.permutations pair_query1294.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0329 pair1294
        329 1294 64 1 11 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0329 pair_query1294
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 23 29 9
        46 3 2 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0358 ordered_query1952
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 29 23 9
        110 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0364 ordered_query1550
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 23 29 5
        110 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0626 ordered_query1948
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 29 23 5
        46 3 5 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0632 ordered_query1546
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0329_1459 :
    rowColumnCheck integerGrams directData pair0329 1459 = true := by
  apply row_decoded_column integerGrams directData pair0329 pair1459
    1459 pair_query1459.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair1459
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0329 pair1459
      5 9 27 28 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0329.permutations pair_query1459.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0329 pair1459
        329 1459 64 1 11 15 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0329 pair_query1459
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 27 28 9
        42 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0362 ordered_query1885
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 28 27 9
        106 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0363 ordered_query1818
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 27 28 5
        106 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0630 ordered_query1881
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 28 27 5
        42 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0631 ordered_query1814
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0329_1581 :
    rowColumnCheck integerGrams directData pair0329 1581 = true := by
  apply row_decoded_column integerGrams directData pair0329 pair1581
    1581 pair_query1581.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair1581
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0329 pair1581
      5 9 30 36 0
      0 0 0 0
      pair_query0329.permutations pair_query1581.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0329 pair1581
        329 1581 64 1 11 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0329 pair_query1581
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 30 36 9
        44 3 2 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0365 ordered_query2421
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 36 30 9
        108 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0371 ordered_query2019
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 30 36 5
        108 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0633 ordered_query2417
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 36 30 5
        44 3 5 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0639 ordered_query2015
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0329_1718 :
    rowColumnCheck integerGrams directData pair0329 1718 = true := by
  apply row_decoded_column integerGrams directData pair0329 pair1718
    1718 pair_query1718.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair1718
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0329 pair1718
      5 9 34 35 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0329.permutations pair_query1718.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0329 pair1718
        329 1718 64 1 11 16 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0329 pair_query1718
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 34 35 9
        40 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0369 ordered_query2354
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 35 34 9
        104 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0370 ordered_query2287
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 34 35 5
        104 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0637 ordered_query2350
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 35 34 5
        40 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0638 ordered_query2283
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0329_1819 :
    rowColumnCheck integerGrams directData pair0329 1819 = true := by
  apply row_decoded_column integerGrams directData pair0329 pair1819
    1819 pair_query1819.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair1819
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0329 pair1819
      5 9 37 43 0
      0 0 0 0
      pair_query0329.permutations pair_query1819.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0329 pair1819
        329 1819 64 1 11 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0329 pair_query1819
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 37 43 9
        13 3 2 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0372 ordered_query2890
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 43 37 9
        77 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0378 ordered_query2488
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 37 43 5
        77 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0640 ordered_query2886
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 43 37 5
        13 3 5 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0646 ordered_query2484
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0329_1928 :
    rowColumnCheck integerGrams directData pair0329 1928 = true := by
  apply row_decoded_column integerGrams directData pair0329 pair1928
    1928 pair_query1928.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair1928
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0329 pair1928
      5 9 41 42 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0329.permutations pair_query1928.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0329 pair1928
        329 1928 64 1 11 17 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0329 pair_query1928
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 41 42 9
        9 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0376 ordered_query2823
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 42 41 9
        73 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0377 ordered_query2756
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 41 42 5
        73 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0644 ordered_query2819
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 42 41 5
        9 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0645 ordered_query2752
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0329_2074 :
    rowColumnCheck integerGrams directData pair0329 2074 = true := by
  apply row_decoded_column integerGrams directData pair0329 pair2074
    2074 pair_query2074.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair2074
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0329 pair2074
      5 9 47 53 0
      0 0 0 0
      pair_query0329.permutations pair_query2074.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0329 pair2074
        329 2074 64 1 11 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0329 pair_query2074
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 47 53 9
        29 3 2 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0382 ordered_query3560
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 53 47 9
        93 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0388 ordered_query3158
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 47 53 5
        93 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0650 ordered_query3556
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 53 47 5
        29 3 5 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0656 ordered_query3154
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0329_2143 :
    rowColumnCheck integerGrams directData pair0329 2143 = true := by
  apply row_decoded_column integerGrams directData pair0329 pair2143
    2143 pair_query2143.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair2143
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0329 pair2143
      5 9 51 52 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0329.permutations pair_query2143.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0329 pair2143
        329 2143 64 1 11 18 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0329 pair_query2143
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 51 52 9
        25 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0386 ordered_query3493
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 52 51 9
        89 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0387 ordered_query3426
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 51 52 5
        89 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0654 ordered_query3489
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 52 51 5
        25 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0655 ordered_query3422
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0329_2229 :
    rowColumnCheck integerGrams directData pair0329 2229 = true := by
  apply row_decoded_column integerGrams directData pair0329 pair2229
    2229 pair_query2229.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair2229
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0329 pair2229
      5 9 57 63 0
      0 0 0 0
      pair_query0329.permutations pair_query2229.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0329 pair2229
        329 2229 64 1 11 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0329 pair_query2229
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 57 63 9
        28 3 2 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0392 ordered_query4230
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 63 57 9
        92 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0398 ordered_query3828
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 57 63 5
        92 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0660 ordered_query4226
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 63 57 5
        28 3 5 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0666 ordered_query3824
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0329_2258 :
    rowColumnCheck integerGrams directData pair0329 2258 = true := by
  apply row_decoded_column integerGrams directData pair0329 pair2258
    2258 pair_query2258.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0329 pair2258
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0329 pair2258
      5 9 61 62 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0329.permutations pair_query2258.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0329 pair2258
        329 2258 64 1 11 19 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0329 pair_query2258
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 61 62 9
        24 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0396 ordered_query4163
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 62 61 9
        88 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0397 ordered_query4096
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 61 62 5
        88 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0664 ordered_query4159
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 62 61 5
        24 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0665 ordered_query4092
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0330_0015 :
    rowColumnCheck integerGrams directData pair0330 15 = true := by
  apply row_decoded_column integerGrams directData pair0330 pair0015
    15 pair_query0015.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair0015
    23865452385123749400000000000 0 (-4)
    (43959003320686355992444273920 + (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0330 pair0015
      5 10 0 15 43959003320686355992444273920
      12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520
      pair_query0330.permutations pair_query0015.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0330 pair0015
        330 15 192 2 12 0 14
        1 1 43959003320686355992444273920 43959003320686355992444273920
        _ _ IntegerQuarticData.holo2 pair_query0330 pair_query0015
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 0 15 10
        12 2 17 27 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query0335 ordered_query1015
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 15 0 10
        204 2 22 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query0350 ordered_query0010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 0 15 5
        204 2 17 27 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query0670 ordered_query1010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 15 0 5
        12 2 22 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query0685 ordered_query0005
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
  · exact scalar056_04

theorem coefficient_0330_0080 :
    rowColumnCheck integerGrams directData pair0330 80 = true := by
  apply row_decoded_column integerGrams directData pair0330 pair0080
    80 pair_query0080.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair0080
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0330 pair0080
      5 10 1 14 0
      0 0 0 0
      pair_query0330.permutations pair_query0080.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0330 pair0080
        330 80 192 2 12 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0330 pair_query0080
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 1 14 10
        4 1 11 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0336 ordered_query0948
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0472 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 14 1 10
        196 2 23 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0349 ordered_query0077
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0653 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 1 14 5
        196 2 18 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0671 ordered_query0943
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0530 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 14 1 5
        4 1 22 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0684 ordered_query0072
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0881 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0330_0144 :
    rowColumnCheck integerGrams directData pair0330 144 = true := by
  apply row_decoded_column integerGrams directData pair0330 pair0144
    144 pair_query0144.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair0144
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0330 pair0144
      5 10 2 13 0
      0 0 0 0
      pair_query0330.permutations pair_query0144.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0330 pair0144
        330 144 192 2 12 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0330 pair_query0144
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 2 13 10
        132 2 19 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0337 ordered_query0881
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 13 2 10
        68 1 21 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0348 ordered_query0144
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0842 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 2 13 5
        68 1 12 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0672 ordered_query0876
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0511 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 13 2 5
        132 2 22 8 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0683 ordered_query0139
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0624 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0330_0207 :
    rowColumnCheck integerGrams directData pair0330 207 = true := by
  apply row_decoded_column integerGrams directData pair0330 pair0207
    207 pair_query0207.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair0207
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0330 pair0207
      5 10 3 12 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0330.permutations pair_query0207.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0330 pair0207
        330 207 192 2 12 1 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0330 pair_query0207
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 3 12 10
        140 2 18 24 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0338 ordered_query0814
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 12 3 10
        76 2 21 9 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0347 ordered_query0211
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0597 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 3 12 5
        76 2 18 24 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0673 ordered_query0809
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 12 3 5
        140 2 21 9 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0682 ordered_query0206
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0597 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0330_0269 :
    rowColumnCheck integerGrams directData pair0330 269 = true := by
  apply row_decoded_column integerGrams directData pair0330 pair0269
    269 pair_query0269.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair0269
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0330 pair0269
      5 10 4 11 0
      0 0 0 0
      pair_query0330.permutations pair_query0269.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0330 pair0269
        330 269 192 2 12 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0330 pair_query0269
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 11 10
        8 1 11 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0339 ordered_query0747
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0472 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 11 4 10
        200 2 26 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0346 ordered_query0278
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 4 11 5
        200 2 21 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0674 ordered_query0742
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 11 4 5
        8 1 22 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0681 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0881 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0330_0330 :
    rowColumnCheck integerGrams directData pair0330 330 = true := by
  apply row_decoded_column integerGrams directData pair0330 pair0330
    330 pair_query0330.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair0330
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0330 pair0330
      5 10 5 10 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query0330.permutations pair_query0330.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0330 pair0330
        330 330 192 2 12 12 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query0330 pair_query0330
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 10 10
        0 0 5 10 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query0680
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0345 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 10 5 10
        192 2 27 27 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query0345 ordered_query0345
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 5 10 5
        192 2 22 22 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query0675 ordered_query0675
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 10 5 5
        0 0 10 5 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query0680 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0675 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_0330_0390 :
    rowColumnCheck integerGrams directData pair0330 390 = true := by
  apply row_decoded_column integerGrams directData pair0330 pair0390
    390 pair_query0390.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair0390
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0330 pair0390
      5 10 6 9 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query0330.permutations pair_query0390.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0330 pair0390
        330 390 192 2 12 13 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query0330 pair_query0390
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 9 10
        128 1 31 32 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0341 ordered_query0613
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 9 6 10
        64 1 31 32 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0344 ordered_query0412
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 6 9 5
        64 1 22 21 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0676 ordered_query0608
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0901 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 9 6 5
        128 1 22 21 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0679 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0901 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_0330_0449 :
    rowColumnCheck integerGrams directData pair0330 449 = true := by
  apply row_decoded_column integerGrams directData pair0330 pair0449
    449 pair_query0449.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair0449
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0330 pair0449
      5 10 7 8 0
      0 0 0 0
      pair_query0330.permutations pair_query0449.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0330 pair0449
        330 449 192 2 12 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0330 pair_query0449
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 8 10
        136 1 21 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0342 ordered_query0546
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0842 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 8 7 10
        72 2 25 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0343 ordered_query0479
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 7 8 5
        72 2 22 20 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0677 ordered_query0541
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 8 7 5
        136 1 12 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0678 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0511 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0330_1105 :
    rowColumnCheck integerGrams directData pair0330 1105 = true := by
  apply row_decoded_column integerGrams directData pair0330 pair1105
    1105 pair_query1105.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair1105
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0330 pair1105
      5 10 19 22 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0330.permutations pair_query1105.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0330 pair1105
        330 1105 192 2 12 2 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0330 pair_query1105
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 19 22 10
        142 3 3 13 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0354 ordered_query1484
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 22 19 10
        78 3 5 10 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0357 ordered_query1283
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 19 22 5
        78 3 3 13 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0689 ordered_query1479
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 22 19 5
        142 3 5 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0692 ordered_query1278
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0330_1420 :
    rowColumnCheck integerGrams directData pair0330 1420 = true := by
  apply row_decoded_column integerGrams directData pair0330 pair1420
    1420 pair_query1420.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair1420
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0330 pair1420
      5 10 26 29 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0330.permutations pair_query1420.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0330 pair1420
        330 1420 192 2 12 3 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0330 pair_query1420
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 26 29 10
        174 3 3 13 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0361 ordered_query1953
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 29 26 10
        110 3 5 10 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0364 ordered_query1752
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 26 29 5
        110 3 3 13 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0696 ordered_query1948
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 29 26 5
        174 3 5 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0699 ordered_query1747
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0330_1686 :
    rowColumnCheck integerGrams directData pair0330 1686 = true := by
  apply row_decoded_column integerGrams directData pair0330 pair1686
    1686 pair_query1686.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair1686
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0330 pair1686
      5 10 33 36 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0330.permutations pair_query1686.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0330 pair1686
        330 1686 192 2 12 4 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0330 pair_query1686
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 33 36 10
        172 3 3 13 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0368 ordered_query2422
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 36 33 10
        108 3 5 10 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0371 ordered_query2221
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 33 36 5
        108 3 3 13 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0703 ordered_query2417
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 36 33 5
        172 3 5 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0706 ordered_query2216
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0330_1903 :
    rowColumnCheck integerGrams directData pair0330 1903 = true := by
  apply row_decoded_column integerGrams directData pair0330 pair1903
    1903 pair_query1903.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair1903
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0330 pair1903
      5 10 40 43 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0330.permutations pair_query1903.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0330 pair1903
        330 1903 192 2 12 5 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0330 pair_query1903
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 40 43 10
        141 3 3 13 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0375 ordered_query2891
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 43 40 10
        77 3 5 10 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0378 ordered_query2690
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 40 43 5
        77 3 3 13 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0710 ordered_query2886
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 43 40 5
        141 3 5 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0713 ordered_query2685
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0330_2128 :
    rowColumnCheck integerGrams directData pair0330 2128 = true := by
  apply row_decoded_column integerGrams directData pair0330 pair2128
    2128 pair_query2128.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair2128
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0330 pair2128
      5 10 50 53 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0330.permutations pair_query2128.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0330 pair2128
        330 2128 192 2 12 6 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0330 pair_query2128
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 50 53 10
        157 3 3 13 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0385 ordered_query3561
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 53 50 10
        93 3 5 10 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0388 ordered_query3360
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 50 53 5
        93 3 3 13 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0720 ordered_query3556
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 53 50 5
        157 3 5 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0723 ordered_query3355
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0330_2253 :
    rowColumnCheck integerGrams directData pair0330 2253 = true := by
  apply row_decoded_column integerGrams directData pair0330 pair2253
    2253 pair_query2253.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0330 pair2253
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0330 pair2253
      5 10 60 63 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0330.permutations pair_query2253.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0330 pair2253
        330 2253 192 2 12 7 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0330 pair_query2253
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 60 63 10
        156 3 3 13 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0395 ordered_query4231
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 63 60 10
        92 3 5 10 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0398 ordered_query4030
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 60 63 5
        92 3 3 13 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0730 ordered_query4226
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 63 60 5
        156 3 5 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0733 ordered_query4025
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0331_0014 :
    rowColumnCheck integerGrams directData pair0331 14 = true := by
  apply row_decoded_column integerGrams directData pair0331 pair0014
    14 pair_query0014.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair0014
    23865452385123749400000000000 0 4
    ((-43959003320686355992444273920) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0331 pair0014
      5 11 0 14 (-43959003320686355992444273920)
      (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520)
      pair_query0331.permutations pair_query0014.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0331 pair0014
        331 14 200 2 13 0 14
        1 1 (-43959003320686355992444273920) (-43959003320686355992444273920)
        _ _ IntegerQuarticData.holo2 pair_query0331 pair_query0014
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 0 14 11
        12 2 17 26 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query0335 ordered_query0949
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 14 0 11
        196 2 23 0 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query0349 ordered_query0011
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0644 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 0 14 5
        196 2 17 26 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query0737 ordered_query0943
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 14 0 5
        12 2 23 0 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query0751 ordered_query0005
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0644 (by decide +kernel))
  · exact scalar056_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0331_0081 :
    rowColumnCheck integerGrams directData pair0331 81 = true := by
  apply row_decoded_column integerGrams directData pair0331 pair0081
    81 pair_query0081.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair0081
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0331 pair0081
      5 11 1 15 0
      0 0 0 0
      pair_query0331.permutations pair_query0081.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0331 pair0081
        331 81 200 2 13 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0331 pair_query0081
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 1 15 11
        4 1 11 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0336 ordered_query1016
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 15 1 11
        204 2 22 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0350 ordered_query0078
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0624 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 1 15 5
        204 2 19 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0738 ordered_query1010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 15 1 5
        4 1 23 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0752 ordered_query0072
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0921 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0331_0143 :
    rowColumnCheck integerGrams directData pair0331 143 = true := by
  apply row_decoded_column integerGrams directData pair0331 pair0143
    143 pair_query0143.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair0143
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0331 pair0143
      5 11 2 12 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0331.permutations pair_query0143.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0331 pair0143
        331 143 200 2 13 1 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0331 pair_query0143
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 2 12 11
        132 2 19 24 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0337 ordered_query0815
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 12 2 11
        76 2 21 8 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0347 ordered_query0145
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 2 12 5
        76 2 19 24 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0739 ordered_query0809
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 12 2 5
        132 2 21 8 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0749 ordered_query0139
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0596 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0331_0208 :
    rowColumnCheck integerGrams directData pair0331 208 = true := by
  apply row_decoded_column integerGrams directData pair0331 pair0208
    208 pair_query0208.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair0208
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0331 pair0208
      5 11 3 13 0
      0 0 0 0
      pair_query0331.permutations pair_query0208.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0331 pair0208
        331 208 200 2 13 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0331 pair_query0208
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 3 13 11
        140 2 18 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0338 ordered_query0882
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0530 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 13 3 11
        68 1 21 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0348 ordered_query0212
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0843 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 3 13 5
        68 1 13 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0740 ordered_query0876
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0551 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 13 3 5
        140 2 23 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0750 ordered_query0206
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0653 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0331_0268 :
    rowColumnCheck integerGrams directData pair0331 268 = true := by
  apply row_decoded_column integerGrams directData pair0331 pair0268
    268 pair_query0268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair0268
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0331 pair0268
      5 11 4 10 0
      0 0 0 0
      pair_query0331.permutations pair_query0268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0331 pair0268
        331 268 200 2 13 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0331 pair_query0268
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 10 11
        8 1 11 22 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0339 ordered_query0681
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0462 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 10 4 11
        192 2 27 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0345 ordered_query0279
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 4 10 5
        192 2 21 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0741 ordered_query0675
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 10 4 5
        8 1 32 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0747 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0331_0331 :
    rowColumnCheck integerGrams directData pair0331 331 = true := by
  apply row_decoded_column integerGrams directData pair0331 pair0331
    331 pair_query0331.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair0331
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0331 pair0331
      5 11 5 11 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query0331.permutations pair_query0331.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0331 pair0331
        331 331 200 2 13 13 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query0331 pair_query0331
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 11 11
        0 0 5 11 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query0748
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0346 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 11 5 11
        200 2 26 26 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query0346 ordered_query0346
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 5 11 5
        200 2 23 23 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query0742 ordered_query0742
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 11 5 5
        0 0 11 5 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query0748 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0742 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_0331_0389 :
    rowColumnCheck integerGrams directData pair0331 389 = true := by
  apply row_decoded_column integerGrams directData pair0331 pair0389
    389 pair_query0389.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair0389
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0331 pair0389
      5 11 6 8 0
      0 0 0 0
      pair_query0331.permutations pair_query0389.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0331 pair0389
        331 389 200 2 13 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0331 pair_query0389
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 8 11
        128 1 31 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0341 ordered_query0547
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 8 6 11
        72 2 25 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0343 ordered_query0413
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0726 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 6 8 5
        72 2 23 20 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0743 ordered_query0541
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 8 6 5
        128 1 12 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0745 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0501 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0331_0450 :
    rowColumnCheck integerGrams directData pair0331 450 = true := by
  apply row_decoded_column integerGrams directData pair0331 pair0450
    450 pair_query0450.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair0450
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0331 pair0450
      5 11 7 9 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query0331.permutations pair_query0450.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0331 pair0450
        331 450 200 2 13 12 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query0331 pair_query0450
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 9 11
        136 1 21 22 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0342 ordered_query0614
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0862 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 9 7 11
        64 1 31 33 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0344 ordered_query0480
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 7 9 5
        64 1 23 21 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0744 ordered_query0608
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0941 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 9 7 5
        136 1 32 31 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0746 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1311 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_0331_1057 :
    rowColumnCheck integerGrams directData pair0331 1057 = true := by
  apply row_decoded_column integerGrams directData pair0331 pair1057
    1057 pair_query1057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair1057
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0331 pair1057
      5 11 18 22 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0331.permutations pair_query1057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0331 pair1057
        331 1057 200 2 13 2 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0331 pair_query1057
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 18 22 11
        134 3 4 13 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0353 ordered_query1485
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 22 18 11
        78 3 5 9 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0357 ordered_query1217
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 18 22 5
        78 3 4 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0755 ordered_query1479
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 22 18 5
        134 3 5 9 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0759 ordered_query1211
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0331_1379 :
    rowColumnCheck integerGrams directData pair0331 1379 = true := by
  apply row_decoded_column integerGrams directData pair0331 pair1379
    1379 pair_query1379.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair1379
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0331 pair1379
      5 11 25 29 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0331.permutations pair_query1379.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0331 pair1379
        331 1379 200 2 13 3 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0331 pair_query1379
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 25 29 11
        166 3 4 13 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0360 ordered_query1954
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 29 25 11
        110 3 5 9 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0364 ordered_query1686
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 25 29 5
        110 3 4 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0762 ordered_query1948
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 29 25 5
        166 3 5 9 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0766 ordered_query1680
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0331_1652 :
    rowColumnCheck integerGrams directData pair0331 1652 = true := by
  apply row_decoded_column integerGrams directData pair0331 pair1652
    1652 pair_query1652.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair1652
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0331 pair1652
      5 11 32 36 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0331.permutations pair_query1652.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0331 pair1652
        331 1652 200 2 13 4 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0331 pair_query1652
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 32 36 11
        164 3 4 13 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0367 ordered_query2423
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 36 32 11
        108 3 5 9 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0371 ordered_query2155
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 32 36 5
        108 3 4 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0769 ordered_query2417
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 36 32 5
        164 3 5 9 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0773 ordered_query2149
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0331_1876 :
    rowColumnCheck integerGrams directData pair0331 1876 = true := by
  apply row_decoded_column integerGrams directData pair0331 pair1876
    1876 pair_query1876.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair1876
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0331 pair1876
      5 11 39 43 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0331.permutations pair_query1876.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0331 pair1876
        331 1876 200 2 13 5 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0331 pair_query1876
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 39 43 11
        133 3 4 13 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0374 ordered_query2892
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 43 39 11
        77 3 5 9 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0378 ordered_query2624
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 39 43 5
        77 3 4 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0776 ordered_query2886
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 43 39 5
        133 3 5 9 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0780 ordered_query2618
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0331_2111 :
    rowColumnCheck integerGrams directData pair0331 2111 = true := by
  apply row_decoded_column integerGrams directData pair0331 pair2111
    2111 pair_query2111.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair2111
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0331 pair2111
      5 11 49 53 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0331.permutations pair_query2111.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0331 pair2111
        331 2111 200 2 13 6 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0331 pair_query2111
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 49 53 11
        149 3 4 13 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0384 ordered_query3562
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 53 49 11
        93 3 5 9 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0388 ordered_query3294
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 49 53 5
        93 3 4 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0786 ordered_query3556
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 53 49 5
        149 3 5 9 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0790 ordered_query3288
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
  · exact scalar063_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0331_2246 :
    rowColumnCheck integerGrams directData pair0331 2246 = true := by
  apply row_decoded_column integerGrams directData pair0331 pair2246
    2246 pair_query2246.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0331 pair2246
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0331 pair2246
      5 11 59 63 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0331.permutations pair_query2246.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0331 pair2246
        331 2246 200 2 13 7 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0331 pair_query2246
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 59 63 11
        148 3 4 13 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0394 ordered_query4232
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 63 59 11
        92 3 5 9 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0398 ordered_query3964
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 59 63 5
        92 3 4 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0796 ordered_query4226
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 63 59 5
        148 3 5 9 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0800 ordered_query3958
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0332_0009 :
    rowColumnCheck integerGrams directData pair0332 9 = true := by
  apply row_decoded_column integerGrams directData pair0332 pair0009
    9 pair_query0009.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair0009
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0332 pair0009
      5 12 0 9 0
      0 0 0 0
      pair_query0332.permutations pair_query0009.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0332 pair0009
        332 9 76 2 11 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0332 pair_query0009
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 0 9 12
        12 2 17 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0335 ordered_query0615
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 9 0 12
        64 1 31 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0344 ordered_query0012
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 0 9 5
        64 1 10 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0804 ordered_query0608
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0421 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 9 0 5
        12 2 24 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0813 ordered_query0005
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0332_0074 :
    rowColumnCheck integerGrams directData pair0332 74 = true := by
  apply row_decoded_column integerGrams directData pair0332 pair0074
    74 pair_query0074.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair0074
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0332 pair0074
      5 12 1 8 0
      0 0 0 0
      pair_query0332.permutations pair_query0074.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0332 pair0074
        332 74 76 2 11 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0332 pair_query0074
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 1 8 12
        4 1 11 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0336 ordered_query0548
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0460 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 8 1 12
        72 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0343 ordered_query0079
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 1 8 5
        72 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0805 ordered_query0541
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 8 1 5
        4 1 30 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0812 ordered_query0072
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1201 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0332_0142 :
    rowColumnCheck integerGrams directData pair0332 142 = true := by
  apply row_decoded_column integerGrams directData pair0332 pair0142
    142 pair_query0142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair0142
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0332 pair0142
      5 12 2 11 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query0332.permutations pair_query0142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0332 pair0142
        332 142 76 2 11 8 14
        (-1) 1 181455657647865285794310501300 (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0332 pair_query0142
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 2 11 12
        132 2 19 21 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query0337 ordered_query0749
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0553 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 11 2 12
        200 2 26 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0346 ordered_query0146
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 2 11 5
        200 2 10 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0806 ordered_query0742
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 11 2 5
        132 2 24 8 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0815 ordered_query0139
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0680 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_0332_0205 :
    rowColumnCheck integerGrams directData pair0332 205 = true := by
  apply row_decoded_column integerGrams directData pair0332 pair0205
    205 pair_query0205.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair0205
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0332 pair0205
      5 12 3 10 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query0332.permutations pair_query0205.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0332 pair0205
        332 205 76 2 11 9 14
        (-1) 1 (-181455657647865285794310501300) 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0332 pair_query0205
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 3 10 12
        140 2 18 21 28
        (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query0338 ordered_query0682
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 10 3 12
        192 2 27 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0345 ordered_query0213
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0757 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 3 10 5
        192 2 10 22 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0807 ordered_query0675
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0302 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 10 3 5
        140 2 24 9 28
        1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0814 ordered_query0206
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_0332_0271 :
    rowColumnCheck integerGrams directData pair0332 271 = true := by
  apply row_decoded_column integerGrams directData pair0332 pair0271
    271 pair_query0271.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair0271
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0332 pair0271
      5 12 4 13 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query0332.permutations pair_query0271.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0332 pair0271
        332 271 76 2 11 10 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0332 pair_query0271
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 13 12
        8 1 11 13 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query0339 ordered_query0883
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0453 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 13 4 12
        68 1 21 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0348 ordered_query0280
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0860 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 4 13 5
        68 1 30 31 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0808 ordered_query0876
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 13 4 5
        8 1 3 1 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0817 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0121 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_0332_0332 :
    rowColumnCheck integerGrams directData pair0332 332 = true := by
  apply row_decoded_column integerGrams directData pair0332 pair0332
    332 pair_query0332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair0332
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0332 pair0332
      5 12 5 12 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query0332.permutations pair_query0332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0332 pair0332
        332 332 76 2 11 11 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0332 pair_query0332
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 12 12
        0 0 5 12 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0340 ordered_query0816
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 12 5 12
        76 2 21 21 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query0347 ordered_query0347
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 5 12 5
        76 2 24 24 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0809 ordered_query0809
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 12 5 5
        0 0 12 5 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0816 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0809 (by decide +kernel))
  · exact scalar056_14

theorem coefficient_0332_0396 :
    rowColumnCheck integerGrams directData pair0332 396 = true := by
  apply row_decoded_column integerGrams directData pair0332 pair0396
    396 pair_query0396.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair0396
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0332 pair0396
      5 12 6 15 0
      0 0 0 0
      pair_query0332.permutations pair_query0396.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0332 pair0396
        332 396 76 2 11 12 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0332 pair_query0396
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 15 12
        128 1 31 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0341 ordered_query1017
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 15 6 12
        204 2 22 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0350 ordered_query0414
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 6 15 5
        204 2 24 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0810 ordered_query1010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 15 6 5
        128 1 3 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0819 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0141 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0332_0455 :
    rowColumnCheck integerGrams directData pair0332 455 = true := by
  apply row_decoded_column integerGrams directData pair0332 pair0455
    455 pair_query0455.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair0455
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0332 pair0455
      5 12 7 14 0
      0 0 0 0
      pair_query0332.permutations pair_query0455.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0332 pair0455
        332 455 76 2 11 13 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0332 pair_query0455
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 14 12
        136 1 21 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0342 ordered_query0950
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0853 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 14 7 12
        196 2 23 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0349 ordered_query0481
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0665 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 7 14 5
        196 2 24 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0811 ordered_query0943
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0698 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 14 7 5
        136 1 3 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0818 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0151 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0332_1007 :
    rowColumnCheck integerGrams directData pair0332 1007 = true := by
  apply row_decoded_column integerGrams directData pair0332 pair1007
    1007 pair_query1007.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair1007
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0332 pair1007
      5 12 17 21 0
      0 0 0 0
      pair_query0332.permutations pair_query1007.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0332 pair1007
        332 1007 76 2 11 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0332 pair_query1007
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 17 21 12
        6 2 2 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0352 ordered_query1419
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 21 17 12
        74 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0356 ordered_query1151
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 17 21 5
        74 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0821 ordered_query1412
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 21 17 5
        6 2 9 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0825 ordered_query1144
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0332_1336 :
    rowColumnCheck integerGrams directData pair0332 1336 = true := by
  apply row_decoded_column integerGrams directData pair0332 pair1336
    1336 pair_query1336.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair1336
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0332 pair1336
      5 12 24 28 0
      0 0 0 0
      pair_query0332.permutations pair_query1336.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0332 pair1336
        332 1336 76 2 11 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0332 pair_query1336
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 24 28 12
        38 2 2 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0359 ordered_query1888
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 28 24 12
        106 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0363 ordered_query1620
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 24 28 5
        106 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0828 ordered_query1881
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 28 24 5
        38 2 9 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0832 ordered_query1613
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0332_1616 :
    rowColumnCheck integerGrams directData pair0332 1616 = true := by
  apply row_decoded_column integerGrams directData pair0332 pair1616
    1616 pair_query1616.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair1616
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0332 pair1616
      5 12 31 35 0
      0 0 0 0
      pair_query0332.permutations pair_query1616.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0332 pair1616
        332 1616 76 2 11 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0332 pair_query1616
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 31 35 12
        36 2 2 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0366 ordered_query2357
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 35 31 12
        104 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0370 ordered_query2089
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 31 35 5
        104 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0835 ordered_query2350
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 35 31 5
        36 2 9 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0839 ordered_query2082
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0263 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0332_1847 :
    rowColumnCheck integerGrams directData pair0332 1847 = true := by
  apply row_decoded_column integerGrams directData pair0332 pair1847
    1847 pair_query1847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair1847
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0332 pair1847
      5 12 38 42 0
      0 0 0 0
      pair_query0332.permutations pair_query1847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0332 pair1847
        332 1847 76 2 11 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0332 pair_query1847
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 38 42 12
        5 2 2 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0373 ordered_query2826
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 42 38 12
        73 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0377 ordered_query2558
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 38 42 5
        73 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0842 ordered_query2819
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 42 38 5
        5 2 9 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0846 ordered_query2551
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0332_2092 :
    rowColumnCheck integerGrams directData pair0332 2092 = true := by
  apply row_decoded_column integerGrams directData pair0332 pair2092
    2092 pair_query2092.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair2092
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0332 pair2092
      5 12 48 52 0
      0 0 0 0
      pair_query0332.permutations pair_query2092.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0332 pair2092
        332 2092 76 2 11 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0332 pair_query2092
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 48 52 12
        21 2 2 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0383 ordered_query3496
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 52 48 12
        89 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0387 ordered_query3228
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 48 52 5
        89 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0852 ordered_query3489
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 52 48 5
        21 2 9 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0856 ordered_query3221
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0332_2237 :
    rowColumnCheck integerGrams directData pair0332 2237 = true := by
  apply row_decoded_column integerGrams directData pair0332 pair2237
    2237 pair_query2237.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0332 pair2237
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0332 pair2237
      5 12 58 62 0
      0 0 0 0
      pair_query0332.permutations pair_query2237.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0332 pair2237
        332 2237 76 2 11 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0332 pair_query2237
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 58 62 12
        20 2 2 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0393 ordered_query4166
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 62 58 12
        88 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0397 ordered_query3898
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 58 62 5
        88 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0862 ordered_query4159
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 62 58 5
        20 2 9 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0866 ordered_query3891
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0263 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0333_0008 :
    rowColumnCheck integerGrams directData pair0333 8 = true := by
  apply row_decoded_column integerGrams directData pair0333 pair0008
    8 pair_query0008.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair0008
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0333 pair0008
      5 13 0 8 0
      0 0 0 0
      pair_query0333.permutations pair_query0008.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0333 pair0008
        333 8 68 1 11 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0333 pair_query0008
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 0 8 13
        12 2 17 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0335 ordered_query0549
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 8 0 13
        72 2 25 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0343 ordered_query0013
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0700 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 0 8 5
        72 2 17 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0871 ordered_query0541
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 8 0 5
        12 2 25 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0879 ordered_query0005
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0700 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0333_0075 :
    rowColumnCheck integerGrams directData pair0333 75 = true := by
  apply row_decoded_column integerGrams directData pair0333 pair0075
    75 pair_query0075.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair0075
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0333 pair0075
      5 13 1 9 0
      0 0 0 0
      pair_query0333.permutations pair_query0075.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0333 pair0075
        333 75 68 1 11 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0333 pair_query0075
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 1 9 13
        4 1 11 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0336 ordered_query0616
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0461 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 9 1 13
        64 1 31 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0344 ordered_query0080
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 1 9 5
        64 1 11 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0872 ordered_query0608
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0461 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 9 1 5
        4 1 31 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0880 ordered_query0072
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1241 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0333_0141 :
    rowColumnCheck integerGrams directData pair0333 141 = true := by
  apply row_decoded_column integerGrams directData pair0333 pair0141
    141 pair_query0141.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair0141
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0333 pair0141
      5 13 2 10 0
      0 0 0 0
      pair_query0333.permutations pair_query0141.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0333 pair0141
        333 141 68 1 11 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0333 pair_query0141
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 2 10 13
        132 2 19 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0337 ordered_query0683
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 10 2 13
        192 2 27 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0345 ordered_query0147
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0764 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 2 10 5
        192 2 19 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0873 ordered_query0675
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0554 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 10 2 5
        132 2 27 8 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0881 ordered_query0139
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0764 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0333_0206 :
    rowColumnCheck integerGrams directData pair0333 206 = true := by
  apply row_decoded_column integerGrams directData pair0333 pair0206
    206 pair_query0206.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair0206
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0333 pair0206
      5 13 3 11 0
      0 0 0 0
      pair_query0333.permutations pair_query0206.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0333 pair0206
        333 206 68 1 11 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0333 pair_query0206
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 3 11 13
        140 2 18 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0338 ordered_query0750
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 11 3 13
        200 2 26 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0346 ordered_query0214
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 3 11 5
        200 2 18 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0874 ordered_query0742
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 11 3 5
        140 2 26 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0882 ordered_query0206
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0333_0270 :
    rowColumnCheck integerGrams directData pair0333 270 = true := by
  apply row_decoded_column integerGrams directData pair0333 pair0270
    270 pair_query0270.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair0270
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0333 pair0270
      5 13 4 12 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0333.permutations pair_query0270.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0333 pair0270
        333 270 68 1 11 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0333 pair_query0270
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 12 13
        8 1 11 3 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0339 ordered_query0817
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 12 4 13
        76 2 21 20 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0347 ordered_query0281
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 4 12 5
        76 2 25 24 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0875 ordered_query0809
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 12 4 5
        8 1 13 1 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0883 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0521 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0333_0333 :
    rowColumnCheck integerGrams directData pair0333 333 = true := by
  apply row_decoded_column integerGrams directData pair0333 pair0333
    333 pair_query0333.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair0333
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0333 pair0333
      5 13 5 13 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query0333.permutations pair_query0333.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0333 pair0333
        333 333 68 1 11 11 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query0333 pair_query0333
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 13 13
        0 0 5 13 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query0884
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 13 5 13
        68 1 21 21 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query0348 ordered_query0348
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0861 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 5 13 5
        68 1 31 31 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query0876 ordered_query0876
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 13 5 5
        0 0 13 5 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query0884 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0876 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_0333_0395 :
    rowColumnCheck integerGrams directData pair0333 395 = true := by
  apply row_decoded_column integerGrams directData pair0333 pair0395
    395 pair_query0395.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair0395
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0333 pair0395
      5 13 6 14 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query0333.permutations pair_query0395.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0333 pair0395
        333 395 68 1 11 12 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query0333 pair_query0395
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 14 13
        128 1 31 23 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0341 ordered_query0951
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1263 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 14 6 13
        196 2 23 22 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0349 ordered_query0415
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0666 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 6 14 5
        196 2 27 26 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0877 ordered_query0943
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0782 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 14 6 5
        128 1 33 21 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0885 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1341 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_0333_0456 :
    rowColumnCheck integerGrams directData pair0333 456 = true := by
  apply row_decoded_column integerGrams directData pair0333 pair0456
    456 pair_query0456.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair0456
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0333 pair0456
      5 13 7 15 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query0333.permutations pair_query0456.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0333 pair0456
        333 456 68 1 11 13 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query0333 pair_query0456
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 15 13
        136 1 21 33 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0342 ordered_query1018
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0873 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 15 7 13
        204 2 22 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0350 ordered_query0482
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 7 15 5
        204 2 26 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0878 ordered_query1010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 15 7 5
        136 1 23 31 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0886 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0951 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_0333_0957 :
    rowColumnCheck integerGrams directData pair0333 957 = true := by
  apply row_decoded_column integerGrams directData pair0333 pair0957
    957 pair_query0957.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair0957
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0333 pair0957
      5 13 16 21 0
      0 0 0 0
      pair_query0333.permutations pair_query0957.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0333 pair0957
        333 957 68 1 11 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0333 pair_query0957
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 16 21 13
        14 3 2 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0351 ordered_query1420
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 21 16 13
        74 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0356 ordered_query1085
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 16 21 5
        74 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0887 ordered_query1412
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 21 16 5
        14 3 6 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0892 ordered_query1077
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0333_1152 :
    rowColumnCheck integerGrams directData pair0333 1152 = true := by
  apply row_decoded_column integerGrams directData pair0333 pair1152
    1152 pair_query1152.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair1152
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0333 pair1152
      5 13 20 22 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0333.permutations pair_query1152.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0333 pair1152
        333 1152 68 1 11 14 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0333 pair_query1152
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 20 22 13
        10 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0355 ordered_query1487
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 22 20 13
        78 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0357 ordered_query1353
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 20 22 5
        78 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0891 ordered_query1479
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 22 20 5
        10 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0893 ordered_query1345
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0333_1293 :
    rowColumnCheck integerGrams directData pair0333 1293 = true := by
  apply row_decoded_column integerGrams directData pair0333 pair1293
    1293 pair_query1293.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair1293
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0333 pair1293
      5 13 23 28 0
      0 0 0 0
      pair_query0333.permutations pair_query1293.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0333 pair1293
        333 1293 68 1 11 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0333 pair_query1293
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 23 28 13
        46 3 2 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0358 ordered_query1889
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 28 23 13
        106 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0363 ordered_query1554
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 23 28 5
        106 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0894 ordered_query1881
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 28 23 5
        46 3 6 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0899 ordered_query1546
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0333_1460 :
    rowColumnCheck integerGrams directData pair0333 1460 = true := by
  apply row_decoded_column integerGrams directData pair0333 pair1460
    1460 pair_query1460.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair1460
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0333 pair1460
      5 13 27 29 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0333.permutations pair_query1460.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0333 pair1460
        333 1460 68 1 11 15 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0333 pair_query1460
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 27 29 13
        42 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0362 ordered_query1956
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 29 27 13
        110 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0364 ordered_query1822
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 27 29 5
        110 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0898 ordered_query1948
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 29 27 5
        42 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0900 ordered_query1814
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0333_1580 :
    rowColumnCheck integerGrams directData pair0333 1580 = true := by
  apply row_decoded_column integerGrams directData pair0333 pair1580
    1580 pair_query1580.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair1580
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0333 pair1580
      5 13 30 35 0
      0 0 0 0
      pair_query0333.permutations pair_query1580.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0333 pair1580
        333 1580 68 1 11 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0333 pair_query1580
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 30 35 13
        44 3 2 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0365 ordered_query2358
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 35 30 13
        104 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0370 ordered_query2023
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 30 35 5
        104 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0901 ordered_query2350
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 35 30 5
        44 3 6 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0906 ordered_query2015
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0333_1719 :
    rowColumnCheck integerGrams directData pair0333 1719 = true := by
  apply row_decoded_column integerGrams directData pair0333 pair1719
    1719 pair_query1719.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair1719
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0333 pair1719
      5 13 34 36 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0333.permutations pair_query1719.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0333 pair1719
        333 1719 68 1 11 16 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0333 pair_query1719
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 34 36 13
        40 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0369 ordered_query2425
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 36 34 13
        108 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0371 ordered_query2291
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 34 36 5
        108 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0905 ordered_query2417
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 36 34 5
        40 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0907 ordered_query2283
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0333_1818 :
    rowColumnCheck integerGrams directData pair0333 1818 = true := by
  apply row_decoded_column integerGrams directData pair0333 pair1818
    1818 pair_query1818.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair1818
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0333 pair1818
      5 13 37 42 0
      0 0 0 0
      pair_query0333.permutations pair_query1818.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0333 pair1818
        333 1818 68 1 11 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0333 pair_query1818
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 37 42 13
        13 3 2 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0372 ordered_query2827
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 42 37 13
        73 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0377 ordered_query2492
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 37 42 5
        73 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0908 ordered_query2819
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 42 37 5
        13 3 6 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0913 ordered_query2484
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0333_1929 :
    rowColumnCheck integerGrams directData pair0333 1929 = true := by
  apply row_decoded_column integerGrams directData pair0333 pair1929
    1929 pair_query1929.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair1929
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0333 pair1929
      5 13 41 43 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0333.permutations pair_query1929.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0333 pair1929
        333 1929 68 1 11 17 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0333 pair_query1929
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 41 43 13
        9 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0376 ordered_query2894
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 43 41 13
        77 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0378 ordered_query2760
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 41 43 5
        77 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0912 ordered_query2886
        mixed_map077 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 43 41 5
        9 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0914 ordered_query2752
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0333_2073 :
    rowColumnCheck integerGrams directData pair0333 2073 = true := by
  apply row_decoded_column integerGrams directData pair0333 pair2073
    2073 pair_query2073.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair2073
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0333 pair2073
      5 13 47 52 0
      0 0 0 0
      pair_query0333.permutations pair_query2073.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0333 pair2073
        333 2073 68 1 11 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0333 pair_query2073
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 47 52 13
        29 3 2 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0382 ordered_query3497
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 52 47 13
        89 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0387 ordered_query3162
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 47 52 5
        89 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0918 ordered_query3489
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 52 47 5
        29 3 6 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0923 ordered_query3154
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0333_2144 :
    rowColumnCheck integerGrams directData pair0333 2144 = true := by
  apply row_decoded_column integerGrams directData pair0333 pair2144
    2144 pair_query2144.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair2144
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0333 pair2144
      5 13 51 53 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0333.permutations pair_query2144.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0333 pair2144
        333 2144 68 1 11 18 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0333 pair_query2144
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 51 53 13
        25 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0386 ordered_query3564
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 53 51 13
        93 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0388 ordered_query3430
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 51 53 5
        93 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0922 ordered_query3556
        mixed_map093 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 53 51 5
        25 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0924 ordered_query3422
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0333_2228 :
    rowColumnCheck integerGrams directData pair0333 2228 = true := by
  apply row_decoded_column integerGrams directData pair0333 pair2228
    2228 pair_query2228.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair2228
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0333 pair2228
      5 13 57 62 0
      0 0 0 0
      pair_query0333.permutations pair_query2228.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0333 pair2228
        333 2228 68 1 11 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0333 pair_query2228
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 57 62 13
        28 3 2 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0392 ordered_query4167
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 62 57 13
        88 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0397 ordered_query3832
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 57 62 5
        88 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0928 ordered_query4159
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 62 57 5
        28 3 6 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0933 ordered_query3824
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0333_2259 :
    rowColumnCheck integerGrams directData pair0333 2259 = true := by
  apply row_decoded_column integerGrams directData pair0333 pair2259
    2259 pair_query2259.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0333 pair2259
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0333 pair2259
      5 13 61 63 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0333.permutations pair_query2259.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0333 pair2259
        333 2259 68 1 11 19 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0333 pair_query2259
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 61 63 13
        24 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0396 ordered_query4234
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 63 61 13
        92 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0398 ordered_query4100
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 61 63 5
        92 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0932 ordered_query4226
        mixed_map092 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 63 61 5
        24 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0934 ordered_query4092
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0334_0011 :
    rowColumnCheck integerGrams directData pair0334 11 = true := by
  apply row_decoded_column integerGrams directData pair0334 pair0011
    11 pair_query0011.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair0011
    23865452385123749400000000000 0 4
    ((-43959003320686355992444273920) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0334 pair0011
      5 14 0 11 (-43959003320686355992444273920)
      (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520)
      pair_query0334.permutations pair_query0011.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0334 pair0011
        334 11 196 2 13 0 14
        1 1 (-43959003320686355992444273920) (-43959003320686355992444273920)
        _ _ IntegerQuarticData.holo2 pair_query0334 pair_query0011
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 0 11 14
        12 2 17 23 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query0335 ordered_query0751
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 11 0 14
        200 2 26 0 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query0346 ordered_query0014
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0728 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 0 11 5
        200 2 17 23 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query0938 ordered_query0742
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 11 0 5
        12 2 26 0 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query0949 ordered_query0005
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0728 (by decide +kernel))
  · exact scalar056_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0334_0076 :
    rowColumnCheck integerGrams directData pair0334 76 = true := by
  apply row_decoded_column integerGrams directData pair0334 pair0076
    76 pair_query0076.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair0076
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0334 pair0076
      5 14 1 10 0
      0 0 0 0
      pair_query0334.permutations pair_query0076.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0334 pair0076
        334 76 196 2 13 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0334 pair_query0076
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 1 10 14
        4 1 11 22 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0336 ordered_query0684
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0462 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 10 1 14
        192 2 27 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0345 ordered_query0081
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0765 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 1 10 5
        192 2 18 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0939 ordered_query0675
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 10 1 5
        4 1 32 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0948 ordered_query0072
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0334_0140 :
    rowColumnCheck integerGrams directData pair0334 140 = true := by
  apply row_decoded_column integerGrams directData pair0334 pair0140
    140 pair_query0140.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair0140
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0334 pair0140
      5 14 2 9 0
      0 0 0 0
      pair_query0334.permutations pair_query0140.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0334 pair0140
        334 140 196 2 13 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0334 pair_query0140
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 2 9 14
        132 2 19 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0337 ordered_query0617
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 9 2 14
        64 1 31 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0344 ordered_query0148
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 2 9 5
        64 1 12 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0940 ordered_query0608
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 9 2 5
        132 2 26 8 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0947 ordered_query0139
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0736 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0334_0203 :
    rowColumnCheck integerGrams directData pair0334 203 = true := by
  apply row_decoded_column integerGrams directData pair0334 pair0203
    203 pair_query0203.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair0203
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0334 pair0203
      5 14 3 8 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0334.permutations pair_query0203.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0334 pair0203
        334 203 196 2 13 1 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0334 pair_query0203
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 3 8 14
        140 2 18 20 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0338 ordered_query0550
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 8 3 14
        72 2 25 9 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0343 ordered_query0215
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 3 8 5
        72 2 18 20 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0941 ordered_query0541
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 8 3 5
        140 2 25 9 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0946 ordered_query0206
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0334_0273 :
    rowColumnCheck integerGrams directData pair0334 273 = true := by
  apply row_decoded_column integerGrams directData pair0334 pair0273
    273 pair_query0273.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair0273
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0334 pair0273
      5 14 4 15 0
      0 0 0 0
      pair_query0334.permutations pair_query0273.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0334 pair0273
        334 273 196 2 13 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0334 pair_query0273
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 15 14
        8 1 11 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0339 ordered_query1019
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 15 4 14
        204 2 22 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0350 ordered_query0282
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 4 15 5
        204 2 25 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0942 ordered_query1010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 15 4 5
        8 1 23 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0953 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0921 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0334_0334 :
    rowColumnCheck integerGrams directData pair0334 334 = true := by
  apply row_decoded_column integerGrams directData pair0334 pair0334
    334 pair_query0334.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair0334
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0334 pair0334
      5 14 5 14 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query0334.permutations pair_query0334.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0334 pair0334
        334 334 196 2 13 13 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query0334 pair_query0334
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 14 14
        0 0 5 14 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query0952
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0349 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 14 5 14
        196 2 23 23 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query0349 ordered_query0349
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 5 14 5
        196 2 26 26 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query0943 ordered_query0943
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 14 5 5
        0 0 14 5 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query0952 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0943 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_0334_0394 :
    rowColumnCheck integerGrams directData pair0334 394 = true := by
  apply row_decoded_column integerGrams directData pair0334 pair0394
    394 pair_query0394.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair0394
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0334 pair0394
      5 14 6 13 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query0334.permutations pair_query0394.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0334 pair0394
        334 394 196 2 13 12 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query0334 pair_query0394
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 13 14
        128 1 31 33 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0341 ordered_query0885
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1273 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 13 6 14
        68 1 21 22 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0348 ordered_query0416
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0862 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 6 13 5
        68 1 32 31 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0944 ordered_query0876
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 13 6 5
        128 1 23 21 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0951 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0941 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_0334_0453 :
    rowColumnCheck integerGrams directData pair0334 453 = true := by
  apply row_decoded_column integerGrams directData pair0334 pair0453
    453 pair_query0453.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair0453
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0334 pair0453
      5 14 7 12 0
      0 0 0 0
      pair_query0334.permutations pair_query0453.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0334 pair0453
        334 453 196 2 13 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0334 pair_query0453
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 12 14
        136 1 21 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0342 ordered_query0818
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0843 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 12 7 14
        76 2 21 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0347 ordered_query0483
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 7 12 5
        76 2 26 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0945 ordered_query0809
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 12 7 5
        136 1 13 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0950 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0551 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0334_1104 :
    rowColumnCheck integerGrams directData pair0334 1104 = true := by
  apply row_decoded_column integerGrams directData pair0334 pair1104
    1104 pair_query1104.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair1104
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0334 pair1104
      5 14 19 21 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0334.permutations pair_query1104.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0334 pair1104
        334 1104 196 2 13 2 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0334 pair_query1104
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 19 21 14
        142 3 3 12 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0354 ordered_query1421
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 21 19 14
        74 3 6 10 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0356 ordered_query1287
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 19 21 5
        74 3 3 12 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0957 ordered_query1412
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 21 19 5
        142 3 6 10 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0959 ordered_query1278
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0334_1419 :
    rowColumnCheck integerGrams directData pair0334 1419 = true := by
  apply row_decoded_column integerGrams directData pair0334 pair1419
    1419 pair_query1419.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair1419
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0334 pair1419
      5 14 26 28 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0334.permutations pair_query1419.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0334 pair1419
        334 1419 196 2 13 3 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0334 pair_query1419
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 26 28 14
        174 3 3 12 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0361 ordered_query1890
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 28 26 14
        106 3 6 10 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0363 ordered_query1756
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 26 28 5
        106 3 3 12 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0964 ordered_query1881
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 28 26 5
        174 3 6 10 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0966 ordered_query1747
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0334_1685 :
    rowColumnCheck integerGrams directData pair0334 1685 = true := by
  apply row_decoded_column integerGrams directData pair0334 pair1685
    1685 pair_query1685.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair1685
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0334 pair1685
      5 14 33 35 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0334.permutations pair_query1685.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0334 pair1685
        334 1685 196 2 13 4 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0334 pair_query1685
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 33 35 14
        172 3 3 12 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0368 ordered_query2359
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 35 33 14
        104 3 6 10 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0370 ordered_query2225
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 33 35 5
        104 3 3 12 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0971 ordered_query2350
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 35 33 5
        172 3 6 10 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0973 ordered_query2216
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0334_1902 :
    rowColumnCheck integerGrams directData pair0334 1902 = true := by
  apply row_decoded_column integerGrams directData pair0334 pair1902
    1902 pair_query1902.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair1902
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0334 pair1902
      5 14 40 42 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0334.permutations pair_query1902.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0334 pair1902
        334 1902 196 2 13 5 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0334 pair_query1902
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 40 42 14
        141 3 3 12 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0375 ordered_query2828
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 42 40 14
        73 3 6 10 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0377 ordered_query2694
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 40 42 5
        73 3 3 12 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0978 ordered_query2819
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 42 40 5
        141 3 6 10 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0980 ordered_query2685
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0334_2127 :
    rowColumnCheck integerGrams directData pair0334 2127 = true := by
  apply row_decoded_column integerGrams directData pair0334 pair2127
    2127 pair_query2127.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair2127
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0334 pair2127
      5 14 50 52 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0334.permutations pair_query2127.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0334 pair2127
        334 2127 196 2 13 6 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0334 pair_query2127
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 50 52 14
        157 3 3 12 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0385 ordered_query3498
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 52 50 14
        89 3 6 10 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0387 ordered_query3364
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 50 52 5
        89 3 3 12 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0988 ordered_query3489
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 52 50 5
        157 3 6 10 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0990 ordered_query3355
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0334_2252 :
    rowColumnCheck integerGrams directData pair0334 2252 = true := by
  apply row_decoded_column integerGrams directData pair0334 pair2252
    2252 pair_query2252.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0334 pair2252
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0334 pair2252
      5 14 60 62 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0334.permutations pair_query2252.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0334 pair2252
        334 2252 196 2 13 7 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0334 pair_query2252
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 60 62 14
        156 3 3 12 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0395 ordered_query4168
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 62 60 14
        88 3 6 10 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0397 ordered_query4034
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 60 62 5
        88 3 3 12 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0998 ordered_query4159
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 62 60 5
        156 3 6 10 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1000 ordered_query4025
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0335_0010 :
    rowColumnCheck integerGrams directData pair0335 10 = true := by
  apply row_decoded_column integerGrams directData pair0335 pair0010
    10 pair_query0010.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair0010
    23865452385123749400000000000 0 (-4)
    (43959003320686355992444273920 + (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0335 pair0010
      5 15 0 10 43959003320686355992444273920
      12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520
      pair_query0335.permutations pair_query0010.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0335 pair0010
        335 10 204 2 12 0 14
        1 1 43959003320686355992444273920 43959003320686355992444273920
        _ _ IntegerQuarticData.holo2 pair_query0335 pair_query0010
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 0 10 15
        12 2 17 22 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query0335 ordered_query0685
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 10 0 15
        192 2 27 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query0345 ordered_query0015
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0756 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 0 10 5
        192 2 17 22 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1005 ordered_query0675
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 10 0 5
        12 2 27 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query1015 ordered_query0005
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0756 (by decide +kernel))
  · exact scalar056_04

theorem coefficient_0335_0077 :
    rowColumnCheck integerGrams directData pair0335 77 = true := by
  apply row_decoded_column integerGrams directData pair0335 pair0077
    77 pair_query0077.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair0077
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0335 pair0077
      5 15 1 11 0
      0 0 0 0
      pair_query0335.permutations pair_query0077.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0335 pair0077
        335 77 204 2 12 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0335 pair_query0077
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 1 11 15
        4 1 11 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0336 ordered_query0752
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0463 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 11 1 15
        200 2 26 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0346 ordered_query0082
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0736 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 1 11 5
        200 2 19 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1006 ordered_query0742
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 11 1 5
        4 1 33 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1016 ordered_query0072
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1321 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0335_0139 :
    rowColumnCheck integerGrams directData pair0335 139 = true := by
  apply row_decoded_column integerGrams directData pair0335 pair0139
    139 pair_query0139.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair0139
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0335 pair0139
      5 15 2 8 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0335.permutations pair_query0139.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0335 pair0139
        335 139 204 2 12 1 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0335 pair_query0139
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 2 8 15
        132 2 19 20 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0337 ordered_query0551
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 8 2 15
        72 2 25 8 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0343 ordered_query0149
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0708 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 2 8 5
        72 2 19 20 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1007 ordered_query0541
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 8 2 5
        132 2 25 8 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query1013 ordered_query0139
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0708 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0335_0204 :
    rowColumnCheck integerGrams directData pair0335 204 = true := by
  apply row_decoded_column integerGrams directData pair0335 pair0204
    204 pair_query0204.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair0204
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0335 pair0204
      5 15 3 9 0
      0 0 0 0
      pair_query0335.permutations pair_query0204.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0335 pair0204
        335 204 204 2 12 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0335 pair_query0204
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 3 9 15
        140 2 18 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0338 ordered_query0618
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 9 3 15
        64 1 31 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0344 ordered_query0216
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 3 9 5
        64 1 13 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1008 ordered_query0608
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 9 3 5
        140 2 27 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1014 ordered_query0206
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0765 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0335_0272 :
    rowColumnCheck integerGrams directData pair0335 272 = true := by
  apply row_decoded_column integerGrams directData pair0335 pair0272
    272 pair_query0272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair0272
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0335 pair0272
      5 15 4 14 0
      0 0 0 0
      pair_query0335.permutations pair_query0272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0335 pair0272
        335 272 204 2 12 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0335 pair_query0272
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 14 15
        8 1 11 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0339 ordered_query0953
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0463 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 14 4 15
        196 2 23 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0349 ordered_query0283
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 4 14 5
        196 2 25 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1009 ordered_query0943
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0726 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 14 4 5
        8 1 33 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1019 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1321 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0335_0335 :
    rowColumnCheck integerGrams directData pair0335 335 = true := by
  apply row_decoded_column integerGrams directData pair0335 pair0335
    335 pair_query0335.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair0335
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0335 pair0335
      5 15 5 15 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query0335.permutations pair_query0335.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0335 pair0335
        335 335 204 2 12 12 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query0335 pair_query0335
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 15 15
        0 0 5 15 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query1020
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0350 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 15 5 15
        204 2 22 22 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query0350 ordered_query0350
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 5 15 5
        204 2 27 27 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1010 ordered_query1010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 15 5 5
        0 0 15 5 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1020 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1010 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_0335_0393 :
    rowColumnCheck integerGrams directData pair0335 393 = true := by
  apply row_decoded_column integerGrams directData pair0335 pair0393
    393 pair_query0393.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair0393
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0335 pair0393
      5 15 6 12 0
      0 0 0 0
      pair_query0335.permutations pair_query0393.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0335 pair0393
        335 393 204 2 12 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0335 pair_query0393
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 12 15
        128 1 31 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0341 ordered_query0819
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 12 6 15
        76 2 21 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0347 ordered_query0417
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 6 12 5
        76 2 27 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1011 ordered_query0809
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 12 6 5
        128 1 13 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1017 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0541 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0335_0454 :
    rowColumnCheck integerGrams directData pair0335 454 = true := by
  apply row_decoded_column integerGrams directData pair0335 pair0454
    454 pair_query0454.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair0454
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0335 pair0454
      5 15 7 13 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query0335.permutations pair_query0454.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0335 pair0454
        335 454 204 2 12 13 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query0335 pair_query0454
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 13 15
        136 1 21 23 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0342 ordered_query0886
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0863 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 13 7 15
        68 1 21 23 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0348 ordered_query0484
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0863 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 7 13 5
        68 1 33 31 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1012 ordered_query0876
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 13 7 5
        136 1 33 31 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1018 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1351 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_0335_1056 :
    rowColumnCheck integerGrams directData pair0335 1056 = true := by
  apply row_decoded_column integerGrams directData pair0335 pair1056
    1056 pair_query1056.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair1056
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0335 pair1056
      5 15 18 21 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0335.permutations pair_query1056.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0335 pair1056
        335 1056 204 2 12 2 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0335 pair_query1056
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 18 21 15
        134 3 4 12 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0353 ordered_query1422
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 21 18 15
        74 3 6 9 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0356 ordered_query1221
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 18 21 5
        74 3 4 12 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1023 ordered_query1412
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 21 18 5
        134 3 6 9 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1026 ordered_query1211
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0335_1378 :
    rowColumnCheck integerGrams directData pair0335 1378 = true := by
  apply row_decoded_column integerGrams directData pair0335 pair1378
    1378 pair_query1378.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair1378
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0335 pair1378
      5 15 25 28 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0335.permutations pair_query1378.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0335 pair1378
        335 1378 204 2 12 3 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0335 pair_query1378
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 25 28 15
        166 3 4 12 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0360 ordered_query1891
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 28 25 15
        106 3 6 9 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0363 ordered_query1690
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 25 28 5
        106 3 4 12 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1030 ordered_query1881
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 28 25 5
        166 3 6 9 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1033 ordered_query1680
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0335_1651 :
    rowColumnCheck integerGrams directData pair0335 1651 = true := by
  apply row_decoded_column integerGrams directData pair0335 pair1651
    1651 pair_query1651.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair1651
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0335 pair1651
      5 15 32 35 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0335.permutations pair_query1651.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0335 pair1651
        335 1651 204 2 12 4 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0335 pair_query1651
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 32 35 15
        164 3 4 12 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0367 ordered_query2360
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 35 32 15
        104 3 6 9 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0370 ordered_query2159
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 32 35 5
        104 3 4 12 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1037 ordered_query2350
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 35 32 5
        164 3 6 9 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1040 ordered_query2149
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0335_1875 :
    rowColumnCheck integerGrams directData pair0335 1875 = true := by
  apply row_decoded_column integerGrams directData pair0335 pair1875
    1875 pair_query1875.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair1875
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0335 pair1875
      5 15 39 42 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0335.permutations pair_query1875.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0335 pair1875
        335 1875 204 2 12 5 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0335 pair_query1875
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 39 42 15
        133 3 4 12 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0374 ordered_query2829
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 42 39 15
        73 3 6 9 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0377 ordered_query2628
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 39 42 5
        73 3 4 12 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1044 ordered_query2819
        mixed_map073 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 42 39 5
        133 3 6 9 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1047 ordered_query2618
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0335_2110 :
    rowColumnCheck integerGrams directData pair0335 2110 = true := by
  apply row_decoded_column integerGrams directData pair0335 pair2110
    2110 pair_query2110.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair2110
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0335 pair2110
      5 15 49 52 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0335.permutations pair_query2110.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0335 pair2110
        335 2110 204 2 12 6 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0335 pair_query2110
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 49 52 15
        149 3 4 12 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0384 ordered_query3499
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 52 49 15
        89 3 6 9 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0387 ordered_query3298
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 49 52 5
        89 3 4 12 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1054 ordered_query3489
        mixed_map089 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 52 49 5
        149 3 6 9 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1057 ordered_query3288
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0335_2245 :
    rowColumnCheck integerGrams directData pair0335 2245 = true := by
  apply row_decoded_column integerGrams directData pair0335 pair2245
    2245 pair_query2245.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0335 pair2245
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0335 pair2245
      5 15 59 62 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0335.permutations pair_query2245.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0335 pair2245
        335 2245 204 2 12 7 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0335 pair_query2245
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 59 62 15
        148 3 4 12 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0394 ordered_query4169
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 62 59 15
        88 3 6 9 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0397 ordered_query3968
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 59 62 5
        88 3 4 12 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1064 ordered_query4159
        mixed_map088 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 62 59 5
        148 3 6 9 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1067 ordered_query3958
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0336_0086 :
    rowColumnCheck integerGrams directData pair0336 86 = true := by
  apply row_decoded_column integerGrams directData pair0336 pair0086
    86 pair_query0086.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0336 pair0086
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0336 pair0086
      5 16 1 20 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0336.permutations pair_query0086.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0336 pair0086
        336 86 14 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0336 pair_query0086
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 1 20 16
        4 1 11 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0336 ordered_query1356
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0454 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 20 1 16
        10 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0355 ordered_query0083
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 1 20 5
        10 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1073 ordered_query1345
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 20 1 5
        4 1 4 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1092 ordered_query0072
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0161 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0336_0275 :
    rowColumnCheck integerGrams directData pair0336 275 = true := by
  apply row_decoded_column integerGrams directData pair0336 pair0275
    275 pair_query0275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0336 pair0275
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0336 pair0275
      5 16 4 17 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0336.permutations pair_query0275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0336 pair0275
        336 275 14 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0336 pair_query0275
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 17 16
        8 1 11 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0339 ordered_query1155
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0454 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 17 4 16
        6 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0352 ordered_query0284
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 4 17 5
        6 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1076 ordered_query1144
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 17 4 5
        8 1 4 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1089 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0161 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0336_0336 :
    rowColumnCheck integerGrams directData pair0336 336 = true := by
  apply row_decoded_column integerGrams directData pair0336 pair0336
    336 pair_query0336.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0336 pair0336
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0336 pair0336
      5 16 5 16 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query0336.permutations pair_query0336.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0336 pair0336
        336 336 14 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0336 pair_query0336
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 16 16
        0 0 5 16 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0340 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0351 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 16 5 16
        14 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query0351 ordered_query0351
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 5 16 5
        14 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1077 ordered_query1077
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 5 5
        0 0 16 5 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1088 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1077 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_0336_0400 :
    rowColumnCheck integerGrams directData pair0336 400 = true := by
  apply row_decoded_column integerGrams directData pair0336 pair0400
    400 pair_query0400.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0336 pair0400
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0336 pair0400
      5 16 6 19 0
      0 0 0 0
      pair_query0336.permutations pair_query0400.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0336 pair0400
        336 400 14 3 2 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0336 pair_query0400
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 19 16
        128 1 31 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0341 ordered_query1289
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 19 6 16
        142 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0354 ordered_query0418
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 6 19 5
        142 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1078 ordered_query1278
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 19 6 5
        128 1 4 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1091 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0336_0459 :
    rowColumnCheck integerGrams directData pair0336 459 = true := by
  apply row_decoded_column integerGrams directData pair0336 pair0459
    459 pair_query0459.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0336 pair0459
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0336 pair0459
      5 16 7 18 0
      0 0 0 0
      pair_query0336.permutations pair_query0459.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0336 pair0459
        336 459 14 3 2 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0336 pair_query0459
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 18 16
        136 1 21 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0342 ordered_query1222
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0854 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 18 7 16
        134 3 4 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0353 ordered_query0485
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 7 18 5
        134 3 7 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1079 ordered_query1211
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 18 7 5
        136 1 4 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1090 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0191 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0336_0580 :
    rowColumnCheck integerGrams directData pair0336 580 = true := by
  apply row_decoded_column integerGrams directData pair0336 pair0580
    580 pair_query0580.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0336 pair0580
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0336 pair0580
      5 16 9 22 0
      0 0 0 0
      pair_query0336.permutations pair_query0580.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0336 pair0580
        336 580 14 3 2 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0336 pair_query0580
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 9 22 16
        64 1 31 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0344 ordered_query1490
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 22 9 16
        78 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0357 ordered_query0619
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 9 22 5
        78 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1081 ordered_query1479
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 22 9 5
        64 1 4 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1094 ordered_query0608
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0181 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0336_0801 :
    rowColumnCheck integerGrams directData pair0336 801 = true := by
  apply row_decoded_column integerGrams directData pair0336 pair0801
    801 pair_query0801.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0336 pair0801
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0336 pair0801
      5 16 13 21 0
      0 0 0 0
      pair_query0336.permutations pair_query0801.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0336 pair0801
        336 801 14 3 2 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0336 pair_query0801
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 13 21 16
        68 1 21 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0348 ordered_query1423
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0854 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 21 13 16
        74 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0356 ordered_query0887
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 13 21 5
        74 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1085 ordered_query1412
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 21 13 5
        68 1 4 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1093 ordered_query0876
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0191 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0336_1342 :
    rowColumnCheck integerGrams directData pair0336 1342 = true := by
  apply row_decoded_column integerGrams directData pair0336 pair1342
    1342 pair_query1342.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0336 pair1342
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0336 pair1342
      5 16 24 34 0
      0 0 0 0
      pair_query0336.permutations pair_query1342.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0336 pair1342
        336 1342 14 3 2 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0336 pair_query1342
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 24 34 16
        38 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0359 ordered_query2294
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 34 24 16
        40 2 2 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0369 ordered_query1624
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 24 34 5
        40 2 24 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1096 ordered_query2283
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0683 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 34 24 5
        38 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1106 ordered_query1613
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0336_1462 :
    rowColumnCheck integerGrams directData pair0336 1462 = true := by
  apply row_decoded_column integerGrams directData pair0336 pair1462
    1462 pair_query1462.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0336 pair1462
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0336 pair1462
      5 16 27 31 0
      0 0 0 0
      pair_query0336.permutations pair_query1462.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0336 pair1462
        336 1462 14 3 2 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0336 pair_query1462
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 27 31 16
        42 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0362 ordered_query2093
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 31 27 16
        36 2 2 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0366 ordered_query1825
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 27 31 5
        36 2 24 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1099 ordered_query2082
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0683 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 31 27 5
        42 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1103 ordered_query1814
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0337_0020 :
    rowColumnCheck integerGrams directData pair0337 20 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair0020
    20 pair_query0020.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair0020
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair0020
      5 17 0 20 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0337.permutations pair_query0020.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair0020
        337 20 6 2 2 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query0020
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 0 20 17
        12 2 17 11 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0335 ordered_query1357
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 20 0 17
        10 2 2 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0355 ordered_query0017
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 0 20 5
        10 2 17 11 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1139 ordered_query1345
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 20 0 5
        12 2 2 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1159 ordered_query0005
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0056 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0337_0274 :
    rowColumnCheck integerGrams directData pair0337 274 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair0274
    274 pair_query0274.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair0274
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair0274
      5 17 4 16 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0337.permutations pair_query0274.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair0274
        337 274 6 2 2 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query0274
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 16 17
        8 1 11 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0339 ordered_query1089
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 16 4 17
        14 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0351 ordered_query0285
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 4 16 5
        14 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1143 ordered_query1077
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 16 4 5
        8 1 14 1 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1155 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0561 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0337_0337 :
    rowColumnCheck integerGrams directData pair0337 337 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair0337
    337 pair_query0337.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair0337
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair0337
      5 17 5 17 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0337.permutations pair_query0337.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair0337
        337 337 6 2 2 2 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query0337
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 17 17
        0 0 5 17 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query1156
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 17 5 17
        6 2 2 2 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query0352 ordered_query0352
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 5 17 5
        6 2 11 11 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1144 ordered_query1144
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 17 5 5
        0 0 17 5 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1156 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1144 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0337_0399 :
    rowColumnCheck integerGrams directData pair0337 399 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair0399
    399 pair_query0399.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair0399
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair0399
      5 17 6 18 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0337.permutations pair_query0399.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair0399
        337 399 6 2 2 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query0399
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 18 17
        128 1 31 24 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0341 ordered_query1223
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 18 6 17
        134 3 4 3 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0353 ordered_query0419
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 6 18 5
        134 3 10 9 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1145 ordered_query1211
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 18 6 5
        128 1 34 21 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1157 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1381 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0337_0460 :
    rowColumnCheck integerGrams directData pair0337 460 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair0460
    460 pair_query0460.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair0460
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair0460
      5 17 7 19 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0337.permutations pair_query0460.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair0460
        337 460 6 2 2 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query0460
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 19 17
        136 1 21 34 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0342 ordered_query1290
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0874 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 19 7 17
        142 3 3 4 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0354 ordered_query0486
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 7 19 5
        142 3 9 10 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1146 ordered_query1278
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 19 7 5
        136 1 24 31 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1158 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0991 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0337_0522 :
    rowColumnCheck integerGrams directData pair0337 522 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair0522
    522 pair_query0522.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair0522
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair0522
      5 17 8 22 0
      0 0 0 0
      pair_query0337.permutations pair_query0522.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair0522
        337 522 6 2 2 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query0522
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 8 22 17
        72 2 25 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0343 ordered_query1491
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0711 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 22 8 17
        78 3 5 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0357 ordered_query0553
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 8 22 5
        78 3 8 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1147 ordered_query1479
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 22 8 5
        72 2 2 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1161 ordered_query0541
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0076 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0337_0747 :
    rowColumnCheck integerGrams directData pair0337 747 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair0747
    747 pair_query0747.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair0747
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair0747
      5 17 12 21 0
      0 0 0 0
      pair_query0337.permutations pair_query0747.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair0747
        337 747 6 2 2 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query0747
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 12 21 17
        76 2 21 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0347 ordered_query1424
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 21 12 17
        74 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0356 ordered_query0821
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 12 21 5
        74 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1151 ordered_query1412
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 21 12 5
        76 2 2 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1160 ordered_query0809
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0080 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0337_1299 :
    rowColumnCheck integerGrams directData pair0337 1299 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair1299
    1299 pair_query1299.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair1299
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair1299
      5 17 23 34 0
      0 0 0 0
      pair_query0337.permutations pair_query1299.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair1299
        337 1299 6 2 2 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query1299
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 23 34 17
        46 3 2 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0358 ordered_query2295
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 34 23 17
        40 2 2 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0369 ordered_query1558
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 23 34 5
        40 2 25 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1162 ordered_query2283
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0711 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 34 23 5
        46 3 14 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1173 ordered_query1546
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0337_1461 :
    rowColumnCheck integerGrams directData pair0337 1461 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair1461
    1461 pair_query1461.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair1461
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair1461
      5 17 27 30 0
      0 0 0 0
      pair_query0337.permutations pair_query1461.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair1461
        337 1461 6 2 2 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query1461
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 27 30 17
        42 2 2 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0362 ordered_query2027
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 30 27 17
        44 3 2 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0365 ordered_query1826
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 27 30 5
        44 3 16 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1166 ordered_query2015
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 30 27 5
        42 2 21 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1169 ordered_query1814
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0599 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0337_1506 :
    rowColumnCheck integerGrams directData pair0337 1506 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair1506
    1506 pair_query1506.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair1506
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair1506
      5 17 28 36 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0337.permutations pair_query1506.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair1506
        337 1506 6 2 2 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query1506
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 28 36 17
        106 3 6 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0363 ordered_query2429
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 36 28 17
        108 3 5 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0371 ordered_query1893
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 28 36 5
        108 3 16 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1167 ordered_query2417
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 36 28 5
        106 3 14 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1175 ordered_query1881
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0264 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0337_1543 :
    rowColumnCheck integerGrams directData pair0337 1543 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair1543
    1543 pair_query1543.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair1543
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair1543
      5 17 29 35 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0337.permutations pair_query1543.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair1543
        337 1543 6 2 2 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query1543
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 29 35 17
        110 3 5 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0364 ordered_query2362
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 35 29 17
        104 3 6 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0370 ordered_query1960
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 29 35 5
        104 3 16 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1168 ordered_query2350
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 35 29 5
        110 3 14 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1174 ordered_query1948
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0337_1930 :
    rowColumnCheck integerGrams directData pair0337 1930 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair1930
    1930 pair_query1930.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair1930
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair1930
      5 17 41 44 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0337.permutations pair_query1930.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair1930
        337 1930 6 2 2 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query1930
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 41 44 17
        9 2 2 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0376 ordered_query2965
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 44 41 17
        15 4 0 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0379 ordered_query2764
        mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 41 44 5
        15 4 1 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1180 ordered_query2953
        mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 44 41 5
        9 2 5 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1183 ordered_query2752
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0151 (by decide +kernel))
  · exact scalar063_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0337_2145 :
    rowColumnCheck integerGrams directData pair0337 2145 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair2145
    2145 pair_query2145.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair2145
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair2145
      5 17 51 54 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0337.permutations pair_query2145.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair2145
        337 2145 6 2 2 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query2145
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 51 54 17
        25 2 2 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0386 ordered_query3635
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 54 51 17
        31 4 0 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0389 ordered_query3434
        mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 51 54 5
        31 4 1 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1190 ordered_query3623
        mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 54 51 5
        25 2 5 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1193 ordered_query3422
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0151 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0337_2260 :
    rowColumnCheck integerGrams directData pair0337 2260 = true := by
  apply row_decoded_column integerGrams directData pair0337 pair2260
    2260 pair_query2260.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0337 pair2260
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0337 pair2260
      5 17 61 64 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0337.permutations pair_query2260.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0337 pair2260
        337 2260 6 2 2 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0337 pair_query2260
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 61 64 17
        24 2 2 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0396 ordered_query4305
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 64 61 17
        30 4 0 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0399 ordered_query4104
        mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 61 64 5
        30 4 1 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1200 ordered_query4293
        mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 64 61 5
        24 2 5 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1203 ordered_query4092
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0151 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0338_0215 :
    rowColumnCheck integerGrams directData pair0338 215 = true := by
  apply row_decoded_column integerGrams directData pair0338 pair0215
    215 pair_query0215.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0338 pair0215
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0338 pair0215
      5 18 3 20 0
      0 0 0 0
      pair_query0338.permutations pair_query0215.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0338 pair0215
        338 215 134 3 4 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0338 pair_query0215
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 3 20 18
        140 2 18 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0338 ordered_query1358
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 20 3 18
        10 2 2 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0355 ordered_query0219
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 3 20 5
        10 2 18 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1209 ordered_query1345
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 20 3 5
        140 2 2 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1226 ordered_query0206
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0065 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0338_0277 :
    rowColumnCheck integerGrams directData pair0338 277 = true := by
  apply row_decoded_column integerGrams directData pair0338 pair0277
    277 pair_query0277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0338 pair0277
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0338 pair0277
      5 18 4 19 0
      0 0 0 0
      pair_query0338.permutations pair_query0277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0338 pair0277
        338 277 134 3 4 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0338 pair_query0277
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 19 18
        8 1 11 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0339 ordered_query1291
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0474 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 19 4 18
        142 3 3 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0354 ordered_query0286
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 4 19 5
        142 3 8 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1210 ordered_query1278
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 19 4 5
        8 1 24 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1225 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0961 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0338_0338 :
    rowColumnCheck integerGrams directData pair0338 338 = true := by
  apply row_decoded_column integerGrams directData pair0338 pair0338
    338 pair_query0338.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0338 pair0338
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0338 pair0338
      5 18 5 18 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0338.permutations pair_query0338.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0338 pair0338
        338 338 134 3 4 4 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0338 pair_query0338
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 18 18
        0 0 5 18 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query1224
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0353 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 18 5 18
        134 3 4 4 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0353 ordered_query0353
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 5 18 5
        134 3 9 9 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1211 ordered_query1211
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 18 5 5
        0 0 18 5 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1224 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1211 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0338_0398 :
    rowColumnCheck integerGrams directData pair0338 398 = true := by
  apply row_decoded_column integerGrams directData pair0338 pair0398
    398 pair_query0398.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0338 pair0398
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0338 pair0398
      5 18 6 17 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0338.permutations pair_query0398.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0338 pair0398
        338 398 134 3 4 3 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0338 pair_query0398
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 17 18
        128 1 31 34 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0341 ordered_query1157
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 17 6 18
        6 2 2 3 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0352 ordered_query0420
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 6 17 5
        6 2 12 11 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1212 ordered_query1144
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 17 6 5
        128 1 24 21 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1223 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0981 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0338_0457 :
    rowColumnCheck integerGrams directData pair0338 457 = true := by
  apply row_decoded_column integerGrams directData pair0338 pair0457
    457 pair_query0457.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0338 pair0457
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0338 pair0457
      5 18 7 16 0
      0 0 0 0
      pair_query0338.permutations pair_query0457.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0338 pair0457
        338 457 134 3 4 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0338 pair_query0457
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 16 18
        136 1 21 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0342 ordered_query1090
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0844 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 16 7 18
        14 3 2 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0351 ordered_query0487
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 7 16 5
        14 3 9 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1213 ordered_query1077
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 16 7 5
        136 1 14 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1222 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0591 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0338_0693 :
    rowColumnCheck integerGrams directData pair0338 693 = true := by
  apply row_decoded_column integerGrams directData pair0338 pair0693
    693 pair_query0693.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0338 pair0693
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0338 pair0693
      5 18 11 22 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0338.permutations pair_query0693.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0338 pair0693
        338 693 134 3 4 5 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0338 pair_query0693
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 11 22 18
        200 2 26 11 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0346 ordered_query1492
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0739 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 22 11 18
        78 3 5 4 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0357 ordered_query0755
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 11 22 5
        78 3 9 13 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1217 ordered_query1479
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 22 11 5
        200 2 2 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1228 ordered_query0742
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0079 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0338_0906 :
    rowColumnCheck integerGrams directData pair0338 906 = true := by
  apply row_decoded_column integerGrams directData pair0338 pair0906
    906 pair_query0906.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0338 pair0906
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0338 pair0906
      5 18 15 21 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0338.permutations pair_query0906.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0338 pair0906
        338 906 134 3 4 6 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0338 pair_query0906
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 15 21 18
        204 2 22 11 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0350 ordered_query1425
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0627 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 21 15 18
        74 3 6 4 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0356 ordered_query1023
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 15 21 5
        74 3 9 12 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1221 ordered_query1412
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 21 15 5
        204 2 2 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1227 ordered_query1010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0083 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0338_1425 :
    rowColumnCheck integerGrams directData pair0338 1425 = true := by
  apply row_decoded_column integerGrams directData pair0338 pair1425
    1425 pair_query1425.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0338 pair1425
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0338 pair1425
      5 18 26 34 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0338.permutations pair_query1425.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0338 pair1425
        338 1425 134 3 4 7 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0338 pair_query1425
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 26 34 18
        174 3 3 17 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0361 ordered_query2296
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 34 26 18
        40 2 2 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0369 ordered_query1760
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 26 34 5
        40 2 26 11 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1232 ordered_query2283
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0739 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 34 26 5
        174 3 14 10 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1240 ordered_query1747
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_0338_1464 :
    rowColumnCheck integerGrams directData pair0338 1464 = true := by
  apply row_decoded_column integerGrams directData pair0338 pair1464
    1464 pair_query1464.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0338 pair1464
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0338 pair1464
      5 18 27 33 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0338.permutations pair_query1464.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0338 pair1464
        338 1464 134 3 4 8 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0338 pair_query1464
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 27 33 18
        42 2 2 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0362 ordered_query2229
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 33 27 18
        172 3 3 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0368 ordered_query1827
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 27 33 5
        172 3 16 10 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1233 ordered_query2216
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 33 27 5
        42 2 22 11 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1239 ordered_query1814
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0627 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0339_0151 :
    rowColumnCheck integerGrams directData pair0339 151 = true := by
  apply row_decoded_column integerGrams directData pair0339 pair0151
    151 pair_query0151.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0339 pair0151
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0339 pair0151
      5 19 2 20 0
      0 0 0 0
      pair_query0339.permutations pair_query0151.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0339 pair0151
        339 151 142 3 3 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0339 pair_query0151
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 2 20 19
        132 2 19 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0337 ordered_query1359
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0543 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 20 2 19
        10 2 2 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0355 ordered_query0153
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 2 20 5
        10 2 19 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1275 ordered_query1345
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0543 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 20 2 5
        132 2 2 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1293 ordered_query0139
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0064 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0339_0276 :
    rowColumnCheck integerGrams directData pair0339 276 = true := by
  apply row_decoded_column integerGrams directData pair0339 pair0276
    276 pair_query0276.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0339 pair0276
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0339 pair0276
      5 19 4 18 0
      0 0 0 0
      pair_query0339.permutations pair_query0276.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0339 pair0276
        339 276 142 3 3 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0339 pair_query0276
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 18 19
        8 1 11 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0339 ordered_query1225
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0464 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 18 4 19
        134 3 4 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0353 ordered_query0287
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 4 18 5
        134 3 8 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1277 ordered_query1211
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 18 4 5
        8 1 34 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1291 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1361 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0339_0339 :
    rowColumnCheck integerGrams directData pair0339 339 = true := by
  apply row_decoded_column integerGrams directData pair0339 pair0339
    339 pair_query0339.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0339 pair0339
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0339 pair0339
      5 19 5 19 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0339.permutations pair_query0339.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0339 pair0339
        339 339 142 3 3 3 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0339 pair_query0339
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 19 19
        0 0 5 19 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0354 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 19 5 19
        142 3 3 3 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0354 ordered_query0354
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 5 19 5
        142 3 10 10 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1278 ordered_query1278
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 5 5
        0 0 19 5 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1278 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0339_0397 :
    rowColumnCheck integerGrams directData pair0339 397 = true := by
  apply row_decoded_column integerGrams directData pair0339 pair0397
    397 pair_query0397.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0339 pair0397
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0339 pair0397
      5 19 6 16 0
      0 0 0 0
      pair_query0339.permutations pair_query0397.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0339 pair0397
        339 397 142 3 3 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0339 pair_query0397
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 16 19
        128 1 31 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0341 ordered_query1091
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 16 6 19
        14 3 2 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0351 ordered_query0421
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 6 16 5
        14 3 10 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1279 ordered_query1077
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 16 6 5
        128 1 14 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1289 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0581 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0339_0458 :
    rowColumnCheck integerGrams directData pair0339 458 = true := by
  apply row_decoded_column integerGrams directData pair0339 pair0458
    458 pair_query0458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0339 pair0458
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0339 pair0458
      5 19 7 17 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0339.permutations pair_query0458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0339 pair0458
        339 458 142 3 3 4 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0339 pair_query0458
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 17 19
        136 1 21 24 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0342 ordered_query1158
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0864 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 17 7 19
        6 2 2 4 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0352 ordered_query0488
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 7 17 5
        6 2 13 11 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1280 ordered_query1144
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 17 7 5
        136 1 34 31 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1290 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1391 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0339_0637 :
    rowColumnCheck integerGrams directData pair0339 637 = true := by
  apply row_decoded_column integerGrams directData pair0339 pair0637
    637 pair_query0637.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0339 pair0637
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0339 pair0637
      5 19 10 22 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0339.permutations pair_query0637.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0339 pair0637
        339 637 142 3 3 5 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0339 pair_query0637
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 10 22 19
        192 2 27 11 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0345 ordered_query1493
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0767 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 22 10 19
        78 3 5 3 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0357 ordered_query0689
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 10 22 5
        78 3 10 13 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1283 ordered_query1479
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 22 10 5
        192 2 2 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1295 ordered_query0675
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0078 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0339_0854 :
    rowColumnCheck integerGrams directData pair0339 854 = true := by
  apply row_decoded_column integerGrams directData pair0339 pair0854
    854 pair_query0854.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0339 pair0854
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0339 pair0854
      5 19 14 21 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0339.permutations pair_query0854.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0339 pair0854
        339 854 142 3 3 6 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0339 pair_query0854
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 14 21 19
        196 2 23 11 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0349 ordered_query1426
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0655 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 21 14 19
        74 3 6 3 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0356 ordered_query0957
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 14 21 5
        74 3 10 12 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1287 ordered_query1412
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 21 14 5
        196 2 2 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1294 ordered_query0943
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0082 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0339_1384 :
    rowColumnCheck integerGrams directData pair0339 1384 = true := by
  apply row_decoded_column integerGrams directData pair0339 pair1384
    1384 pair_query1384.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0339 pair1384
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0339 pair1384
      5 19 25 34 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query0339.permutations pair_query1384.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0339 pair1384
        339 1384 142 3 3 7 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0339 pair_query1384
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 25 34 19
        166 3 4 17 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0360 ordered_query2297
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 34 25 19
        40 2 2 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0369 ordered_query1694
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 25 34 5
        40 2 27 11 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1298 ordered_query2283
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0767 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 34 25 5
        166 3 14 9 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1307 ordered_query1680
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0261 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_0339_1463 :
    rowColumnCheck integerGrams directData pair0339 1463 = true := by
  apply row_decoded_column integerGrams directData pair0339 pair1463
    1463 pair_query1463.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0339 pair1463
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0339 pair1463
      5 19 27 32 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0339.permutations pair_query1463.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0339 pair1463
        339 1463 142 3 3 8 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0339 pair_query1463
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 27 32 19
        42 2 2 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0362 ordered_query2163
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 32 27 19
        164 3 4 15 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0367 ordered_query1828
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 27 32 5
        164 3 16 9 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1300 ordered_query2149
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 32 27 5
        42 2 23 11 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1305 ordered_query1814
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0655 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0340_0017 :
    rowColumnCheck integerGrams directData pair0340 17 = true := by
  apply row_decoded_column integerGrams directData pair0340 pair0017
    17 pair_query0017.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair0017
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0340 pair0017
      5 20 0 17 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0340.permutations pair_query0017.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0340 pair0017
        340 17 10 2 2 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0340 pair_query0017
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 0 17 20
        12 2 17 2 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0335 ordered_query1159
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0478 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 17 0 20
        6 2 2 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0352 ordered_query0020
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 0 17 5
        6 2 17 11 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1340 ordered_query1144
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 17 0 5
        12 2 11 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1357 ordered_query0005
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0308 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0340_0082 :
    rowColumnCheck integerGrams directData pair0340 82 = true := by
  apply row_decoded_column integerGrams directData pair0340 pair0082
    82 pair_query0082.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair0082
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0340 pair0082
      5 20 1 16 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0340.permutations pair_query0082.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0340 pair0082
        340 82 10 2 2 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0340 pair_query0082
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 1 16 20
        4 1 11 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0336 ordered_query1092
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 16 1 20
        14 3 2 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0351 ordered_query0087
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 1 16 5
        14 3 11 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1341 ordered_query1077
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 16 1 5
        4 1 14 1 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1356 ordered_query0072
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0561 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0340_0150 :
    rowColumnCheck integerGrams directData pair0340 150 = true := by
  apply row_decoded_column integerGrams directData pair0340 pair0150
    150 pair_query0150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair0150
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0340 pair0150
      5 20 2 19 0
      0 0 0 0
      pair_query0340.permutations pair_query0150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0340 pair0150
        340 150 10 2 2 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0340 pair_query0150
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 2 19 20
        132 2 19 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0337 ordered_query1293
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0534 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 19 2 20
        142 3 3 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0354 ordered_query0154
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 2 19 5
        142 3 11 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1342 ordered_query1278
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 19 2 5
        132 2 11 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1359 ordered_query0139
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0316 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0340_0213 :
    rowColumnCheck integerGrams directData pair0340 213 = true := by
  apply row_decoded_column integerGrams directData pair0340 pair0213
    213 pair_query0213.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair0213
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0340 pair0213
      5 20 3 18 0
      0 0 0 0
      pair_query0340.permutations pair_query0213.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0340 pair0213
        340 213 10 2 2 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0340 pair_query0213
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 3 18 20
        140 2 18 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0338 ordered_query1226
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0506 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 18 3 20
        134 3 4 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0353 ordered_query0221
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 3 18 5
        134 3 11 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1343 ordered_query1211
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0207 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 18 3 5
        140 2 11 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1358 ordered_query0206
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0317 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0340_0340 :
    rowColumnCheck integerGrams directData pair0340 340 = true := by
  apply row_decoded_column integerGrams directData pair0340 pair0340
    340 pair_query0340.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair0340
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0340 pair0340
      5 20 5 20 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0340.permutations pair_query0340.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0340 pair0340
        340 340 10 2 2 2 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0340 pair_query0340
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 20 20
        0 0 5 20 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0355 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 20 5 20
        10 2 2 2 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query0355 ordered_query0355
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 5 20 5
        10 2 11 11 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1345 ordered_query1345
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 5 5
        0 0 20 5 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1345 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0340_0579 :
    rowColumnCheck integerGrams directData pair0340 579 = true := by
  apply row_decoded_column integerGrams directData pair0340 pair0579
    579 pair_query0579.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair0579
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0340 pair0579
      5 20 9 21 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0340.permutations pair_query0579.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0340 pair0579
        340 579 10 2 2 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0340 pair_query0579
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 9 21 20
        64 1 31 24 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0344 ordered_query1427
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 21 9 20
        74 3 6 5 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0356 ordered_query0623
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 9 21 5
        74 3 13 12 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1349 ordered_query1412
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 21 9 5
        64 1 34 21 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1361 ordered_query0608
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1381 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0340_0802 :
    rowColumnCheck integerGrams directData pair0340 802 = true := by
  apply row_decoded_column integerGrams directData pair0340 pair0802
    802 pair_query0802.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair0802
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0340 pair0802
      5 20 13 22 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0340.permutations pair_query0802.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0340 pair0802
        340 802 10 2 2 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0340 pair_query0802
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 13 22 20
        68 1 21 34 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0348 ordered_query1494
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0874 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 22 13 20
        78 3 5 6 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0357 ordered_query0891
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 13 22 5
        78 3 12 13 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1353 ordered_query1479
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 22 13 5
        68 1 24 31 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1362 ordered_query0876
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0991 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0340_1296 :
    rowColumnCheck integerGrams directData pair0340 1296 = true := by
  apply row_decoded_column integerGrams directData pair0340 pair1296
    1296 pair_query1296.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair1296
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0340 pair1296
      5 20 23 31 0
      0 0 0 0
      pair_query0340.permutations pair_query1296.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0340 pair1296
        340 1296 10 2 2 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0340 pair_query1296
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 23 31 20
        46 3 2 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0358 ordered_query2097
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 31 23 20
        36 2 2 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0366 ordered_query1561
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 23 31 5
        36 2 25 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1363 ordered_query2082
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0711 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 31 23 5
        46 3 15 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1371 ordered_query1546
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0277 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0340_1338 :
    rowColumnCheck integerGrams directData pair0340 1338 = true := by
  apply row_decoded_column integerGrams directData pair0340 pair1338
    1338 pair_query1338.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair1338
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0340 pair1338
      5 20 24 30 0
      0 0 0 0
      pair_query0340.permutations pair_query1338.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0340 pair1338
        340 1338 10 2 2 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0340 pair_query1338
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 24 30 20
        38 2 2 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0359 ordered_query2030
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 30 24 20
        44 3 2 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0365 ordered_query1628
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 24 30 5
        44 3 17 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1364 ordered_query2015
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 30 24 5
        38 2 21 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1370 ordered_query1613
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0599 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0340_1383 :
    rowColumnCheck integerGrams directData pair0340 1383 = true := by
  apply row_decoded_column integerGrams directData pair0340 pair1383
    1383 pair_query1383.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair1383
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0340 pair1383
      5 20 25 33 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0340.permutations pair_query1383.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0340 pair1383
        340 1383 10 2 2 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0340 pair_query1383
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 25 33 20
        166 3 4 16 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0360 ordered_query2231
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 33 25 20
        172 3 3 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0368 ordered_query1695
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 25 33 5
        172 3 17 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1365 ordered_query2216
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 33 25 5
        166 3 15 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1373 ordered_query1680
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0279 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0340_1423 :
    rowColumnCheck integerGrams directData pair0340 1423 = true := by
  apply row_decoded_column integerGrams directData pair0340 pair1423
    1423 pair_query1423.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair1423
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0340 pair1423
      5 20 26 32 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0340.permutations pair_query1423.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0340 pair1423
        340 1423 10 2 2 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0340 pair_query1423
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 26 32 20
        174 3 3 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0361 ordered_query2164
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 32 26 20
        164 3 4 14 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0367 ordered_query1762
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 26 32 5
        164 3 17 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1366 ordered_query2149
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 32 26 5
        174 3 15 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1372 ordered_query1747
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0340_1849 :
    rowColumnCheck integerGrams directData pair0340 1849 = true := by
  apply row_decoded_column integerGrams directData pair0340 pair1849
    1849 pair_query1849.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair1849
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0340 pair1849
      5 20 38 44 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0340.permutations pair_query1849.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0340 pair1849
        340 1849 10 2 2 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0340 pair_query1849
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 38 44 20
        5 2 2 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0373 ordered_query2968
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 44 38 20
        15 4 0 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0379 ordered_query2566
        mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 38 44 5
        15 4 2 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1378 ordered_query2953
        mixed_map015 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 44 38 5
        5 2 5 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1384 ordered_query2551
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0151 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0340_2094 :
    rowColumnCheck integerGrams directData pair0340 2094 = true := by
  apply row_decoded_column integerGrams directData pair0340 pair2094
    2094 pair_query2094.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair2094
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0340 pair2094
      5 20 48 54 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0340.permutations pair_query2094.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0340 pair2094
        340 2094 10 2 2 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0340 pair_query2094
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 48 54 20
        21 2 2 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0383 ordered_query3638
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 54 48 20
        31 4 0 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0389 ordered_query3236
        mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 48 54 5
        31 4 2 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1388 ordered_query3623
        mixed_map031 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 54 48 5
        21 2 5 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1394 ordered_query3221
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0151 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0340_2239 :
    rowColumnCheck integerGrams directData pair0340 2239 = true := by
  apply row_decoded_column integerGrams directData pair0340 pair2239
    2239 pair_query2239.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0340 pair2239
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0340 pair2239
      5 20 58 64 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0340.permutations pair_query2239.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0340 pair2239
        340 2239 10 2 2 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0340 pair_query2239
        holo_map010 holo_dim2 holo_nums2
        entry_holo2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 58 64 20
        20 2 2 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0393 ordered_query4308
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 64 58 20
        30 4 0 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0399 ordered_query3906
        mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 58 64 5
        30 4 2 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1398 ordered_query4293
        mixed_map030 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 64 58 5
        20 2 5 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1404 ordered_query3891
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0151 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0341_0088 :
    rowColumnCheck integerGrams directData pair0341 88 = true := by
  apply row_decoded_column integerGrams directData pair0341 pair0088
    88 pair_query0088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0341 pair0088
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0341 pair0088
      5 21 1 22 0
      0 0 0 0
      pair_query0341.permutations pair_query0088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0341 pair0088
        341 88 74 3 6 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0341 pair_query0088
        holo_map074 holo_dim3 holo_nums3
        entry_holo3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 1 22 21
        4 1 11 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0336 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0474 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 22 1 21
        78 3 5 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0357 ordered_query0088
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 1 22 5
        78 3 11 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1408 ordered_query1479
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 1 5
        4 1 24 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1429 ordered_query0072
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0961 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0341_0341 :
    rowColumnCheck integerGrams directData pair0341 341 = true := by
  apply row_decoded_column integerGrams directData pair0341 pair0341
    341 pair_query0341.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0341 pair0341
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0341 pair0341
      5 21 5 21 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0341.permutations pair_query0341.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0341 pair0341
        341 341 74 3 6 6 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0341 pair_query0341
        holo_map074 holo_dim3 holo_nums3
        entry_holo3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 21 21
        0 0 5 21 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0356 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 21 5 21
        74 3 6 6 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0356 ordered_query0356
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 5 21 5
        74 3 12 12 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1412 ordered_query1412
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 5 5
        0 0 21 5 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1412 (by decide +kernel))
  · exact scalar056_13

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0341_0578 :
    rowColumnCheck integerGrams directData pair0341 578 = true := by
  apply row_decoded_column integerGrams directData pair0341 pair0578
    578 pair_query0578.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0341 pair0578
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0341 pair0578
      5 21 9 20 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0341.permutations pair_query0578.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0341 pair0578
        341 578 74 3 6 5 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0341 pair_query0578
        holo_map074 holo_dim3 holo_nums3
        entry_holo3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 9 20 21
        64 1 31 34 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0344 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1274 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 20 9 21
        10 2 2 3 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0355 ordered_query0624
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 9 20 5
        10 2 12 11 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1416 ordered_query1345
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 9 5
        64 1 24 21 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1427 ordered_query0608
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0981 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0341_0743 :
    rowColumnCheck integerGrams directData pair0341 743 = true := by
  apply row_decoded_column integerGrams directData pair0341 pair0743
    743 pair_query0743.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0341 pair0743
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0341 pair0743
      5 21 12 17 0
      0 0 0 0
      pair_query0341.permutations pair_query0743.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0341 pair0743
        341 743 74 3 6 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0341 pair_query0743
        holo_map074 holo_dim3 holo_nums3
        entry_holo3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 12 17 21
        76 2 21 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0347 ordered_query1160
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0590 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 17 12 21
        6 2 2 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0352 ordered_query0825
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 12 17 5
        6 2 18 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1419 ordered_query1144
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 17 12 5
        76 2 11 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1424 ordered_query0809
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0332 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0341_0796 :
    rowColumnCheck integerGrams directData pair0341 796 = true := by
  apply row_decoded_column integerGrams directData pair0341 pair0796
    796 pair_query0796.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0341 pair0796
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0341 pair0796
      5 21 13 16 0
      0 0 0 0
      pair_query0341.permutations pair_query0796.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0341 pair0796
        341 796 74 3 6 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0341 pair_query0796
        holo_map074 holo_dim3 holo_nums3
        entry_holo3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 13 16 21
        68 1 21 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0348 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0844 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 16 13 21
        14 3 2 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0351 ordered_query0892
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 13 16 5
        14 3 12 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1420 ordered_query1077
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 13 5
        68 1 14 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1423 ordered_query0876
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0591 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0341_0852 :
    rowColumnCheck integerGrams directData pair0341 852 = true := by
  apply row_decoded_column integerGrams directData pair0341 pair0852
    852 pair_query0852.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0341 pair0852
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0341 pair0852
      5 21 14 19 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0341.permutations pair_query0852.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0341 pair0852
        341 852 74 3 6 3 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0341 pair_query0852
        holo_map074 holo_dim3 holo_nums3
        entry_holo3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 14 19 21
        196 2 23 2 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0349 ordered_query1294
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0646 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 19 14 21
        142 3 3 6 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0354 ordered_query0959
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 14 19 5
        142 3 12 10 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1421 ordered_query1278
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 19 14 5
        196 2 11 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1426 ordered_query0943
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0334 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0341_0903 :
    rowColumnCheck integerGrams directData pair0341 903 = true := by
  apply row_decoded_column integerGrams directData pair0341 pair0903
    903 pair_query0903.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0341 pair0903
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0341 pair0903
      5 21 15 18 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0341.permutations pair_query0903.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0341 pair0903
        341 903 74 3 6 4 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0341 pair_query0903
        holo_map074 holo_dim3 holo_nums3
        entry_holo3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 15 18 21
        204 2 22 2 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0350 ordered_query1227
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 18 15 21
        134 3 4 6 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0353 ordered_query1026
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 15 18 5
        134 3 12 9 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1422 ordered_query1211
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 18 15 5
        204 2 11 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1425 ordered_query1010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0335 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0341_1344 :
    rowColumnCheck integerGrams directData pair0341 1344 = true := by
  apply row_decoded_column integerGrams directData pair0341 pair1344
    1344 pair_query1344.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0341 pair1344
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0341 pair1344
      5 21 24 36 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0341.permutations pair_query1344.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0341 pair1344
        341 1344 74 3 6 7 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0341 pair_query1344
        holo_map074 holo_dim3 holo_nums3
        entry_holo3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 24 36 21
        38 2 2 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0359 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 36 24 21
        108 3 5 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0371 ordered_query1629
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 24 36 5
        108 3 17 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1431 ordered_query2417
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 24 5
        38 2 22 11 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1443 ordered_query1613
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0627 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0341_1539 :
    rowColumnCheck integerGrams directData pair0341 1539 = true := by
  apply row_decoded_column integerGrams directData pair0341 pair1539
    1539 pair_query1539.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0341 pair1539
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0341 pair1539
      5 21 29 31 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0341.permutations pair_query1539.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0341 pair1539
        341 1539 74 3 6 8 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0341 pair_query1539
        holo_map074 holo_dim3 holo_nums3
        entry_holo3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 29 31 21
        110 3 5 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0364 ordered_query2098
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 31 29 21
        36 2 2 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0366 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 31 5
        36 2 26 11 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1436 ordered_query2082
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0739 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 31 29 5
        110 3 15 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1438 ordered_query1948
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0283 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_0342_0087 :
    rowColumnCheck integerGrams directData pair0342 87 = true := by
  apply row_decoded_column integerGrams directData pair0342 pair0087
    87 pair_query0087.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0342 pair0087
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0342 pair0087
      5 22 1 21 0
      0 0 0 0
      pair_query0342.permutations pair_query0087.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0342 pair0087
        342 87 78 3 5 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0342 pair_query0087
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 1 21 22
        4 1 11 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0336 ordered_query1429
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0464 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 21 1 22
        74 3 6 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0356 ordered_query0089
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 1 21 5
        74 3 11 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1475 ordered_query1412
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 21 1 5
        4 1 34 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1495 ordered_query0072
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1361 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0342_0342 :
    rowColumnCheck integerGrams directData pair0342 342 = true := by
  apply row_decoded_column integerGrams directData pair0342 pair0342
    342 pair_query0342.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0342 pair0342
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0342 pair0342
      5 22 5 22 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0342.permutations pair_query0342.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0342 pair0342
        342 342 78 3 5 5 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0342 pair_query0342
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 22 22
        0 0 5 22 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query1496
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0357 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 22 5 22
        78 3 5 5 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0357 ordered_query0357
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 5 22 5
        78 3 13 13 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1479 ordered_query1479
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 22 5 5
        0 0 22 5 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1496 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1479 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0342_0517 :
    rowColumnCheck integerGrams directData pair0342 517 = true := by
  apply row_decoded_column integerGrams directData pair0342 pair0517
    517 pair_query0517.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0342 pair0517
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0342 pair0517
      5 22 8 17 0
      0 0 0 0
      pair_query0342.permutations pair_query0517.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0342 pair0517
        342 517 78 3 5 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0342 pair_query0517
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 8 17 22
        72 2 25 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0343 ordered_query1161
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0702 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 17 8 22
        6 2 2 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0352 ordered_query0558
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 8 17 5
        6 2 19 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1482 ordered_query1144
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0543 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 17 8 5
        72 2 11 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1491 ordered_query0541
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0328 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0342_0574 :
    rowColumnCheck integerGrams directData pair0342 574 = true := by
  apply row_decoded_column integerGrams directData pair0342 pair0574
    574 pair_query0574.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0342 pair0574
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0342 pair0574
      5 22 9 16 0
      0 0 0 0
      pair_query0342.permutations pair_query0574.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0342 pair0574
        342 574 78 3 5 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0342 pair_query0574
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 9 16 22
        64 1 31 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0344 ordered_query1094
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 16 9 22
        14 3 2 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0351 ordered_query0625
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 9 16 5
        14 3 13 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1483 ordered_query1077
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 16 9 5
        64 1 14 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1490 ordered_query0608
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0581 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0342_0634 :
    rowColumnCheck integerGrams directData pair0342 634 = true := by
  apply row_decoded_column integerGrams directData pair0342 pair0634
    634 pair_query0634.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0342 pair0634
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0342 pair0634
      5 22 10 19 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0342.permutations pair_query0634.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0342 pair0634
        342 634 78 3 5 3 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0342 pair_query0634
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 10 19 22
        192 2 27 2 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0345 ordered_query1295
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0758 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 19 10 22
        142 3 3 5 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0354 ordered_query0692
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 10 19 5
        142 3 13 10 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1484 ordered_query1278
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 19 10 5
        192 2 11 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1493 ordered_query0675
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0330 (by decide +kernel))
  · exact scalar056_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0342_0689 :
    rowColumnCheck integerGrams directData pair0342 689 = true := by
  apply row_decoded_column integerGrams directData pair0342 pair0689
    689 pair_query0689.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0342 pair0689
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0342 pair0689
      5 22 11 18 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0342.permutations pair_query0689.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0342 pair0689
        342 689 78 3 5 4 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0342 pair_query0689
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 11 18 22
        200 2 26 2 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0346 ordered_query1228
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0730 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 18 11 22
        134 3 4 5 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0353 ordered_query0759
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 11 18 5
        134 3 13 9 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1485 ordered_query1211
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 18 11 5
        200 2 11 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1492 ordered_query0742
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0331 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0342_0800 :
    rowColumnCheck integerGrams directData pair0342 800 = true := by
  apply row_decoded_column integerGrams directData pair0342 pair0800
    800 pair_query0800.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0342 pair0800
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0342 pair0800
      5 22 13 20 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0342.permutations pair_query0800.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0342 pair0800
        342 800 78 3 5 6 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0342 pair_query0800
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 13 20 22
        68 1 21 24 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0348 ordered_query1362
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0864 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 20 13 22
        10 2 2 4 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0355 ordered_query0893
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 13 20 5
        10 2 13 11 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1487 ordered_query1345
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 20 13 5
        68 1 34 31 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1494 ordered_query0876
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1391 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0342_1343 :
    rowColumnCheck integerGrams directData pair0342 1343 = true := by
  apply row_decoded_column integerGrams directData pair0342 pair1343
    1343 pair_query1343.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0342 pair1343
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0342 pair1343
      5 22 24 35 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0342.permutations pair_query1343.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0342 pair1343
        342 1343 78 3 5 7 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0342 pair_query1343
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 24 35 22
        38 2 2 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0359 ordered_query2367
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 35 24 22
        104 3 6 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0370 ordered_query1630
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 24 35 5
        104 3 17 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1498 ordered_query2350
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 35 24 5
        38 2 23 11 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1509 ordered_query1613
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0655 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0342_1501 :
    rowColumnCheck integerGrams directData pair0342 1501 = true := by
  apply row_decoded_column integerGrams directData pair0342 pair1501
    1501 pair_query1501.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0342 pair1501
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0342 pair1501
      5 22 28 31 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query0342.permutations pair_query1501.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0342 pair1501
        342 1501 78 3 5 8 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0342 pair_query1501
        holo_map078 holo_dim3 holo_nums3
        entry_holo3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 28 31 22
        106 3 6 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0363 ordered_query2099
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 31 28 22
        36 2 2 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0366 ordered_query1898
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 28 31 5
        36 2 27 11 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1502 ordered_query2082
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0767 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 31 28 5
        106 3 15 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1505 ordered_query1881
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_0343_0093 :
    rowColumnCheck integerGrams directData pair0343 93 = true := by
  apply row_decoded_column integerGrams directData pair0343 pair0093
    93 pair_query0093.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0343 pair0093
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0343 pair0093
      5 23 1 27 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0343.permutations pair_query0093.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0343 pair0093
        343 93 46 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0343 pair_query0093
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 1 27 23
        4 1 11 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0336 ordered_query1832
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0455 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 27 1 23
        42 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0362 ordered_query0090
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 1 27 5
        42 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1542 ordered_query1814
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 27 1 5
        4 1 5 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1568 ordered_query0072
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0201 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0343_0282 :
    rowColumnCheck integerGrams directData pair0343 282 = true := by
  apply row_decoded_column integerGrams directData pair0343 pair0282
    282 pair_query0282.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0343 pair0282
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0343 pair0282
      5 23 4 24 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0343.permutations pair_query0282.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0343 pair0282
        343 282 46 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0343 pair_query0282
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 24 23
        8 1 11 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0339 ordered_query1631
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0455 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 24 4 23
        38 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0359 ordered_query0291
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 4 24 5
        38 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1545 ordered_query1613
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 24 4 5
        8 1 5 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1565 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0201 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0343_0343 :
    rowColumnCheck integerGrams directData pair0343 343 = true := by
  apply row_decoded_column integerGrams directData pair0343 pair0343
    343 pair_query0343.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0343 pair0343
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0343 pair0343
      5 23 5 23 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query0343.permutations pair_query0343.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0343 pair0343
        343 343 46 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0343 pair_query0343
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 23 23
        0 0 5 23 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0340 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0358 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 23 5 23
        46 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query0358 ordered_query0358
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 5 23 5
        46 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1546 ordered_query1546
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 5 5
        0 0 23 5 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1546 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_0343_0407 :
    rowColumnCheck integerGrams directData pair0343 407 = true := by
  apply row_decoded_column integerGrams directData pair0343 pair0407
    407 pair_query0407.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0343 pair0407
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0343 pair0407
      5 23 6 26 0
      0 0 0 0
      pair_query0343.permutations pair_query0407.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0343 pair0407
        343 407 46 3 2 3 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0343 pair_query0407
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 26 23
        128 1 31 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0341 ordered_query1765
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 26 6 23
        174 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0361 ordered_query0425
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 6 26 5
        174 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1547 ordered_query1747
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 26 6 5
        128 1 5 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1567 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0343_0466 :
    rowColumnCheck integerGrams directData pair0343 466 = true := by
  apply row_decoded_column integerGrams directData pair0343 pair0466
    466 pair_query0466.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0343 pair0466
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0343 pair0466
      5 23 7 25 0
      0 0 0 0
      pair_query0343.permutations pair_query0466.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0343 pair0466
        343 466 46 3 2 4 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0343 pair_query0466
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 25 23
        136 1 21 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0342 ordered_query1698
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0855 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 25 7 23
        166 3 4 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0360 ordered_query0492
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0074 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 7 25 5
        166 3 7 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1548 ordered_query1680
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0135 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 25 7 5
        136 1 5 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1566 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0231 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0343_0587 :
    rowColumnCheck integerGrams directData pair0343 587 = true := by
  apply row_decoded_column integerGrams directData pair0343 pair0587
    587 pair_query0587.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0343 pair0587
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0343 pair0587
      5 23 9 29 0
      0 0 0 0
      pair_query0343.permutations pair_query0587.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0343 pair0587
        343 587 46 3 2 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0343 pair_query0587
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 9 29 23
        64 1 31 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0344 ordered_query1966
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 29 9 23
        110 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0364 ordered_query0626
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 9 29 5
        110 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1550 ordered_query1948
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 29 9 5
        64 1 5 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1570 ordered_query0608
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0221 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0343_0808 :
    rowColumnCheck integerGrams directData pair0343 808 = true := by
  apply row_decoded_column integerGrams directData pair0343 pair0808
    808 pair_query0808.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0343 pair0808
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0343 pair0808
      5 23 13 28 0
      0 0 0 0
      pair_query0343.permutations pair_query0808.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0343 pair0808
        343 808 46 3 2 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0343 pair_query0808
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 13 28 23
        68 1 21 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0348 ordered_query1899
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0855 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 28 13 23
        106 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0363 ordered_query0894
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 13 28 5
        106 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1554 ordered_query1881
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 28 13 5
        68 1 5 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1569 ordered_query0876
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0231 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0343_1020 :
    rowColumnCheck integerGrams directData pair0343 1020 = true := by
  apply row_decoded_column integerGrams directData pair0343 pair1020
    1020 pair_query1020.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0343 pair1020
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0343 pair1020
      5 23 17 34 0
      0 0 0 0
      pair_query0343.permutations pair_query1020.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0343 pair1020
        343 1020 46 3 2 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0343 pair_query1020
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 17 34 23
        6 2 2 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0352 ordered_query2301
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 34 17 23
        40 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0369 ordered_query1162
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 17 34 5
        40 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1558 ordered_query2283
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 34 17 5
        6 2 20 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1575 ordered_query1144
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0343_1161 :
    rowColumnCheck integerGrams directData pair0343 1161 = true := by
  apply row_decoded_column integerGrams directData pair0343 pair1161
    1161 pair_query1161.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0343 pair1161
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0343 pair1161
      5 23 20 31 0
      0 0 0 0
      pair_query0343.permutations pair_query1161.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0343 pair1161
        343 1161 46 3 2 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0343 pair_query1161
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 20 31 23
        10 2 2 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0355 ordered_query2100
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 31 20 23
        36 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0366 ordered_query1363
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 20 31 5
        36 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1561 ordered_query2082
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 31 20 5
        10 2 20 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1572 ordered_query1345
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0344_0027 :
    rowColumnCheck integerGrams directData pair0344 27 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair0027
    27 pair_query0027.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair0027
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair0027
      5 24 0 27 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0344.permutations pair_query0027.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair0027
        344 27 38 2 2 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query0027
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 0 27 24
        12 2 17 12 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0335 ordered_query1833
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0488 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 27 0 24
        42 2 2 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0362 ordered_query0024
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 0 27 5
        42 2 17 11 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1608 ordered_query1814
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 27 0 5
        12 2 3 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1635 ordered_query0005
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0084 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0344_0281 :
    rowColumnCheck integerGrams directData pair0344 281 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair0281
    281 pair_query0281.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair0281
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair0281
      5 24 4 23 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0344.permutations pair_query0281.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair0281
        344 281 38 2 2 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query0281
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 23 24
        8 1 11 5 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0339 ordered_query1565
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 23 4 24
        46 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0358 ordered_query0292
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 4 23 5
        46 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1612 ordered_query1546
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 23 4 5
        8 1 15 1 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1631 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0601 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0344_0344 :
    rowColumnCheck integerGrams directData pair0344 344 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair0344
    344 pair_query0344.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair0344
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair0344
      5 24 5 24 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0344.permutations pair_query0344.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair0344
        344 344 38 2 2 2 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query0344
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 24 24
        0 0 5 24 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query1632
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0359 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 24 5 24
        38 2 2 2 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query0359 ordered_query0359
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 5 24 5
        38 2 11 11 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1613 ordered_query1613
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 24 5 5
        0 0 24 5 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1632 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1613 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0344_0406 :
    rowColumnCheck integerGrams directData pair0344 406 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair0406
    406 pair_query0406.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair0406
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair0406
      5 24 6 25 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0344.permutations pair_query0406.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair0406
        344 406 38 2 2 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query0406
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 25 24
        128 1 31 25 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0341 ordered_query1699
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 25 6 24
        166 3 4 3 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0360 ordered_query0426
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0075 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 6 25 5
        166 3 10 9 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1614 ordered_query1680
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 25 6 5
        128 1 35 21 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1633 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1421 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0344_0467 :
    rowColumnCheck integerGrams directData pair0344 467 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair0467
    467 pair_query0467.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair0467
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair0467
      5 24 7 26 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0344.permutations pair_query0467.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair0467
        344 467 38 2 2 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query0467
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 26 24
        136 1 21 35 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0342 ordered_query1766
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0875 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 26 7 24
        174 3 3 4 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0361 ordered_query0493
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 7 26 5
        174 3 9 10 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1615 ordered_query1747
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 26 7 5
        136 1 25 31 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1634 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1031 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0344_0529 :
    rowColumnCheck integerGrams directData pair0344 529 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair0529
    529 pair_query0529.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair0529
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair0529
      5 24 8 29 0
      0 0 0 0
      pair_query0344.permutations pair_query0529.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair0529
        344 529 38 2 2 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query0529
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 8 29 24
        72 2 25 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0343 ordered_query1967
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0712 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 29 8 24
        110 3 5 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0364 ordered_query0560
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 8 29 5
        110 3 8 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1616 ordered_query1948
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 29 8 5
        72 2 3 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1637 ordered_query0541
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0104 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0344_0754 :
    rowColumnCheck integerGrams directData pair0344 754 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair0754
    754 pair_query0754.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair0754
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair0754
      5 24 12 28 0
      0 0 0 0
      pair_query0344.permutations pair_query0754.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair0754
        344 754 38 2 2 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query0754
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 12 28 24
        76 2 21 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0347 ordered_query1900
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0600 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 28 12 24
        106 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0363 ordered_query0828
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 12 28 5
        106 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1620 ordered_query1881
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 28 12 5
        76 2 3 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1636 ordered_query0809
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0108 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0344_0970 :
    rowColumnCheck integerGrams directData pair0344 970 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair0970
    970 pair_query0970.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair0970
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair0970
      5 24 16 34 0
      0 0 0 0
      pair_query0344.permutations pair_query0970.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair0970
        344 970 38 2 2 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query0970
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 16 34 24
        14 3 2 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0351 ordered_query2302
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 34 16 24
        40 2 2 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0369 ordered_query1096
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 16 34 5
        40 2 21 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1624 ordered_query2283
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 34 16 5
        14 3 14 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1642 ordered_query1077
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0344_1160 :
    rowColumnCheck integerGrams directData pair0344 1160 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair1160
    1160 pair_query1160.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair1160
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair1160
      5 24 20 30 0
      0 0 0 0
      pair_query0344.permutations pair_query1160.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair1160
        344 1160 38 2 2 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query1160
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 20 30 24
        10 2 2 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0355 ordered_query2034
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 30 20 24
        44 3 2 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0365 ordered_query1364
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 20 30 5
        44 3 14 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1628 ordered_query2015
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 30 20 5
        10 2 21 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1638 ordered_query1345
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0599 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0344_1212 :
    rowColumnCheck integerGrams directData pair0344 1212 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair1212
    1212 pair_query1212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair1212
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair1212
      5 24 21 36 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0344.permutations pair_query1212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair1212
        344 1212 38 2 2 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query1212
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 21 36 24
        74 3 6 17 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0356 ordered_query2436
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 36 21 24
        108 3 5 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0371 ordered_query1431
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 21 36 5
        108 3 14 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1629 ordered_query2417
        mixed_map108 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 36 21 5
        74 3 14 12 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1644 ordered_query1412
        mixed_map074 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0264 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0344_1256 :
    rowColumnCheck integerGrams directData pair0344 1256 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair1256
    1256 pair_query1256.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair1256
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair1256
      5 24 22 35 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0344.permutations pair_query1256.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair1256
        344 1256 38 2 2 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query1256
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 22 35 24
        78 3 5 17 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0357 ordered_query2369
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 35 22 24
        104 3 6 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0370 ordered_query1498
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 22 35 5
        104 3 14 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1630 ordered_query2350
        mixed_map104 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 35 22 5
        78 3 14 13 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1643 ordered_query1479
        mixed_map078 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
  · exact scalar063_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0344_1931 :
    rowColumnCheck integerGrams directData pair0344 1931 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair1931
    1931 pair_query1931.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair1931
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair1931
      5 24 41 45 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0344.permutations pair_query1931.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair1931
        344 1931 38 2 2 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query1931
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 41 45 24
        9 2 2 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0376 ordered_query3039
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 45 41 24
        47 4 0 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0380 ordered_query2771
        mixed_map047 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 41 45 5
        47 4 1 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1649 ordered_query3020
        mixed_map047 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 45 41 5
        9 2 6 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1653 ordered_query2752
        mixed_map009 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0179 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0344_2146 :
    rowColumnCheck integerGrams directData pair0344 2146 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair2146
    2146 pair_query2146.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair2146
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair2146
      5 24 51 55 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0344.permutations pair_query2146.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair2146
        344 2146 38 2 2 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query2146
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 51 55 24
        25 2 2 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0386 ordered_query3709
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 55 51 24
        63 4 0 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0390 ordered_query3441
        mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 51 55 5
        63 4 1 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1659 ordered_query3690
        mixed_map063 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 55 51 5
        25 2 6 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1663 ordered_query3422
        mixed_map025 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0179 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0344_2261 :
    rowColumnCheck integerGrams directData pair0344 2261 = true := by
  apply row_decoded_column integerGrams directData pair0344 pair2261
    2261 pair_query2261.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0344 pair2261
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0344 pair2261
      5 24 61 65 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0344.permutations pair_query2261.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0344 pair2261
        344 2261 38 2 2 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0344 pair_query2261
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 61 65 24
        24 2 2 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0396 ordered_query4379
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 65 61 24
        62 4 0 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0400 ordered_query4111
        mixed_map062 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 61 65 5
        62 4 1 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1669 ordered_query4360
        mixed_map062 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 65 61 5
        24 2 6 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1673 ordered_query4092
        First066Data.first066_mixed_map024 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0179 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0345_0222 :
    rowColumnCheck integerGrams directData pair0345 222 = true := by
  apply row_decoded_column integerGrams directData pair0345 pair0222
    222 pair_query0222.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0345 pair0222
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0345 pair0222
      5 25 3 27 0
      0 0 0 0
      pair_query0345.permutations pair_query0222.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0345 pair0222
        345 222 166 3 4 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0345 pair_query0222
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 3 27 25
        140 2 18 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0338 ordered_query1834
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0516 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 27 3 25
        42 2 2 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0362 ordered_query0226
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 3 27 5
        42 2 18 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1678 ordered_query1814
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 27 3 5
        140 2 3 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1702 ordered_query0206
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0093 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0345_0284 :
    rowColumnCheck integerGrams directData pair0345 284 = true := by
  apply row_decoded_column integerGrams directData pair0345 pair0284
    284 pair_query0284.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0345 pair0284
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0345 pair0284
      5 25 4 26 0
      0 0 0 0
      pair_query0345.permutations pair_query0284.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0345 pair0284
        345 284 166 3 4 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0345 pair_query0284
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 26 25
        8 1 11 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0339 ordered_query1767
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0475 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 26 4 25
        174 3 3 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0361 ordered_query0293
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 4 26 5
        174 3 8 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1679 ordered_query1747
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 26 4 5
        8 1 25 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1701 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1001 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0345_0345 :
    rowColumnCheck integerGrams directData pair0345 345 = true := by
  apply row_decoded_column integerGrams directData pair0345 pair0345
    345 pair_query0345.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0345 pair0345
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0345 pair0345
      5 25 5 25 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0345.permutations pair_query0345.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0345 pair0345
        345 345 166 3 4 4 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0345 pair_query0345
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 25 25
        0 0 5 25 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query1700
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0360 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 25 5 25
        166 3 4 4 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0360 ordered_query0360
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 5 25 5
        166 3 9 9 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1680 ordered_query1680
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 25 5 5
        0 0 25 5 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1700 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1680 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0345_0405 :
    rowColumnCheck integerGrams directData pair0345 405 = true := by
  apply row_decoded_column integerGrams directData pair0345 pair0405
    405 pair_query0405.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0345 pair0405
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0345 pair0405
      5 25 6 24 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0345.permutations pair_query0405.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0345 pair0405
        345 405 166 3 4 3 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0345 pair_query0405
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 24 25
        128 1 31 35 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0341 ordered_query1633
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1275 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 24 6 25
        38 2 2 3 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0359 ordered_query0427
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 6 24 5
        38 2 12 11 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1681 ordered_query1613
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 24 6 5
        128 1 25 21 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1699 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1021 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0345_0464 :
    rowColumnCheck integerGrams directData pair0345 464 = true := by
  apply row_decoded_column integerGrams directData pair0345 pair0464
    464 pair_query0464.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0345 pair0464
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0345 pair0464
      5 25 7 23 0
      0 0 0 0
      pair_query0345.permutations pair_query0464.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0345 pair0464
        345 464 166 3 4 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0345 pair_query0464
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 23 25
        136 1 21 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0342 ordered_query1566
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0845 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 23 7 25
        46 3 2 4 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0358 ordered_query0494
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 7 23 5
        46 3 9 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1682 ordered_query1546
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 23 7 5
        136 1 15 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1698 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0631 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0345_0700 :
    rowColumnCheck integerGrams directData pair0345 700 = true := by
  apply row_decoded_column integerGrams directData pair0345 pair0700
    700 pair_query0700.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0345 pair0700
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0345 pair0700
      5 25 11 29 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0345.permutations pair_query0700.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0345 pair0700
        345 700 166 3 4 5 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0345 pair_query0700
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 11 29 25
        200 2 26 12 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0346 ordered_query1968
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0740 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 29 11 25
        110 3 5 4 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0364 ordered_query0762
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 11 29 5
        110 3 9 13 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1686 ordered_query1948
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 29 11 5
        200 2 3 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1704 ordered_query0742
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0107 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0345_0913 :
    rowColumnCheck integerGrams directData pair0345 913 = true := by
  apply row_decoded_column integerGrams directData pair0345 pair0913
    913 pair_query0913.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0345 pair0913
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0345 pair0913
      5 25 15 28 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0345.permutations pair_query0913.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0345 pair0913
        345 913 166 3 4 6 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0345 pair_query0913
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 15 28 25
        204 2 22 12 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0350 ordered_query1901
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0628 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 28 15 25
        106 3 6 4 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0363 ordered_query1030
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 15 28 5
        106 3 9 12 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1690 ordered_query1881
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 28 15 5
        204 2 3 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1703 ordered_query1010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0111 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0345_1117 :
    rowColumnCheck integerGrams directData pair0345 1117 = true := by
  apply row_decoded_column integerGrams directData pair0345 pair1117
    1117 pair_query1117.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0345 pair1117
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0345 pair1117
      5 25 19 34 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query0345.permutations pair_query1117.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0345 pair1117
        345 1117 166 3 4 7 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0345 pair_query1117
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 19 34 25
        142 3 3 17 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0354 ordered_query2303
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 34 19 25
        40 2 2 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0369 ordered_query1298
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 19 34 5
        40 2 22 11 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1694 ordered_query2283
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0627 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 34 19 5
        142 3 14 10 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1709 ordered_query1278
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_0345_1163 :
    rowColumnCheck integerGrams directData pair0345 1163 = true := by
  apply row_decoded_column integerGrams directData pair0345 pair1163
    1163 pair_query1163.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0345 pair1163
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0345 pair1163
      5 25 20 33 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0345.permutations pair_query1163.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0345 pair1163
        345 1163 166 3 4 8 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0345 pair_query1163
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 20 33 25
        10 2 2 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0355 ordered_query2236
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 33 20 25
        172 3 3 17 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0368 ordered_query1365
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 20 33 5
        172 3 14 10 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1695 ordered_query2216
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 33 20 5
        10 2 22 11 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1708 ordered_query1345
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0627 (by decide +kernel))
  · exact scalar056_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0346_0158 :
    rowColumnCheck integerGrams directData pair0346 158 = true := by
  apply row_decoded_column integerGrams directData pair0346 pair0158
    158 pair_query0158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0346 pair0158
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0346 pair0158
      5 26 2 27 0
      0 0 0 0
      pair_query0346.permutations pair_query0158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0346 pair0158
        346 158 174 3 3 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0346 pair_query0158
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 2 27 26
        132 2 19 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0337 ordered_query1835
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0544 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 27 2 26
        42 2 2 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0362 ordered_query0160
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 2 27 5
        42 2 19 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1744 ordered_query1814
        mixed_map042 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0543 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 27 2 5
        132 2 3 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1769 ordered_query0139
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0092 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0346_0283 :
    rowColumnCheck integerGrams directData pair0346 283 = true := by
  apply row_decoded_column integerGrams directData pair0346 pair0283
    283 pair_query0283.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0346 pair0283
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0346 pair0283
      5 26 4 25 0
      0 0 0 0
      pair_query0346.permutations pair_query0283.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0346 pair0283
        346 283 174 3 3 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0346 pair_query0283
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 4 25 26
        8 1 11 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0339 ordered_query1701
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0465 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 25 4 26
        166 3 4 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0360 ordered_query0294
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0073 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 4 25 5
        166 3 8 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1746 ordered_query1680
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 25 4 5
        8 1 35 1 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1767 ordered_query0273
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1401 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0346_0346 :
    rowColumnCheck integerGrams directData pair0346 346 = true := by
  apply row_decoded_column integerGrams directData pair0346 pair0346
    346 pair_query0346.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0346 pair0346
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0346 pair0346
      5 26 5 26 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0346.permutations pair_query0346.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0346 pair0346
        346 346 174 3 3 3 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0346 pair_query0346
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 5 26 26
        0 0 5 26 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0340 ordered_query1768
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0361 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 26 5 26
        174 3 3 3 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0361 ordered_query0361
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 5 26 5
        174 3 10 10 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1747 ordered_query1747
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 26 5 5
        0 0 26 5 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1768 ordered_query0340
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1747 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0346_0404 :
    rowColumnCheck integerGrams directData pair0346 404 = true := by
  apply row_decoded_column integerGrams directData pair0346 pair0404
    404 pair_query0404.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0346 pair0404
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0346 pair0404
      5 26 6 23 0
      0 0 0 0
      pair_query0346.permutations pair_query0404.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0346 pair0404
        346 404 174 3 3 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0346 pair_query0404
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 6 23 26
        128 1 31 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0341 ordered_query1567
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 23 6 26
        46 3 2 3 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0358 ordered_query0428
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 6 23 5
        46 3 10 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1748 ordered_query1546
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 23 6 5
        128 1 15 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1765 ordered_query0407
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0621 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0346_0465 :
    rowColumnCheck integerGrams directData pair0346 465 = true := by
  apply row_decoded_column integerGrams directData pair0346 pair0465
    465 pair_query0465.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0346 pair0465
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0346 pair0465
      5 26 7 24 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0346.permutations pair_query0465.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0346 pair0465
        346 465 174 3 3 4 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0346 pair_query0465
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 7 24 26
        136 1 21 25 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0342 ordered_query1634
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0865 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 24 7 26
        38 2 2 4 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0359 ordered_query0495
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 7 24 5
        38 2 13 11 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1749 ordered_query1613
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 24 7 5
        136 1 35 31 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1766 ordered_query0474
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1431 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0346_0644 :
    rowColumnCheck integerGrams directData pair0346 644 = true := by
  apply row_decoded_column integerGrams directData pair0346 pair0644
    644 pair_query0644.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0346 pair0644
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0346 pair0644
      5 26 10 29 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0346.permutations pair_query0644.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0346 pair0644
        346 644 174 3 3 5 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0346 pair_query0644
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 10 29 26
        192 2 27 12 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0345 ordered_query1969
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0768 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 29 10 26
        110 3 5 3 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0364 ordered_query0696
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 10 29 5
        110 3 10 13 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1752 ordered_query1948
        mixed_map110 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 29 10 5
        192 2 3 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1771 ordered_query0675
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0106 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0346_0861 :
    rowColumnCheck integerGrams directData pair0346 861 = true := by
  apply row_decoded_column integerGrams directData pair0346 pair0861
    861 pair_query0861.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0346 pair0861
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0346 pair0861
      5 26 14 28 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0346.permutations pair_query0861.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0346 pair0861
        346 861 174 3 3 6 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0346 pair_query0861
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 14 28 26
        196 2 23 12 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0349 ordered_query1902
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0656 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 28 14 26
        106 3 6 3 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0363 ordered_query0964
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 14 28 5
        106 3 10 12 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1756 ordered_query1881
        mixed_map106 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 28 14 5
        196 2 3 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1770 ordered_query0943
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0110 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0346_1069 :
    rowColumnCheck integerGrams directData pair0346 1069 = true := by
  apply row_decoded_column integerGrams directData pair0346 pair1069
    1069 pair_query1069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0346 pair1069
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0346 pair1069
      5 26 18 34 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0346.permutations pair_query1069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0346 pair1069
        346 1069 174 3 3 7 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0346 pair_query1069
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 18 34 26
        134 3 4 17 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0353 ordered_query2304
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 34 18 26
        40 2 2 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0369 ordered_query1232
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 18 34 5
        40 2 23 11 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1760 ordered_query2283
        First066Data.first066_mixed_map040 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0655 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 34 18 5
        134 3 14 9 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1776 ordered_query1211
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0261 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_0346_1162 :
    rowColumnCheck integerGrams directData pair0346 1162 = true := by
  apply row_decoded_column integerGrams directData pair0346 pair1162
    1162 pair_query1162.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0346 pair1162
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0346 pair1162
      5 26 20 32 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0346.permutations pair_query1162.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0346 pair1162
        346 1162 174 3 3 8 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0346 pair_query1162
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 20 32 26
        10 2 2 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0355 ordered_query2170
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 32 20 26
        164 3 4 17 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0367 ordered_query1366
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 20 32 5
        164 3 14 9 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1762 ordered_query2149
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0261 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 32 20 5
        10 2 23 11 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1774 ordered_query1345
        mixed_map010 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0655 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0347_0024 :
    rowColumnCheck integerGrams directData pair0347 24 = true := by
  apply row_decoded_column integerGrams directData pair0347 pair0024
    24 pair_query0024.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0347 pair0024
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0347 pair0024
      5 27 0 24 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0347.permutations pair_query0024.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0347 pair0024
        347 24 42 2 2 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0347 pair_query0024
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 0 24 27
        12 2 17 3 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0335 ordered_query1635
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 24 0 27
        38 2 2 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0359 ordered_query0027
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 0 24 5
        38 2 17 11 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1809 ordered_query1613
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 24 0 5
        12 2 12 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1833 ordered_query0005
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0336 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0347_0089 :
    rowColumnCheck integerGrams directData pair0347 89 = true := by
  apply row_decoded_column integerGrams directData pair0347 pair0089
    89 pair_query0089.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0347 pair0089
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0347 pair0089
      5 27 1 23 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0347.permutations pair_query0089.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0347 pair0089
        347 89 42 2 2 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0347 pair_query0089
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 1 23 27
        4 1 11 5 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0336 ordered_query1568
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 23 1 27
        46 3 2 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0358 ordered_query0094
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 1 23 5
        46 3 11 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1810 ordered_query1546
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 23 1 5
        4 1 15 1 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1832 ordered_query0072
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0601 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0347_0157 :
    rowColumnCheck integerGrams directData pair0347 157 = true := by
  apply row_decoded_column integerGrams directData pair0347 pair0157
    157 pair_query0157.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0347 pair0157
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0347 pair0157
      5 27 2 26 0
      0 0 0 0
      pair_query0347.permutations pair_query0157.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0347 pair0157
        347 157 42 2 2 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0347 pair_query0157
        holo_map042 holo_dim2 holo_nums2
        entry_holo2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 2 26 27
        132 2 19 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0337 ordered_query1769
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0535 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 5 26 2 27
        174 3 3 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0361 ordered_query0161
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 2 26 5
        174 3 11 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1811 ordered_query1747
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 26 2 5
        132 2 12 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1835 ordered_query0139
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0344 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
