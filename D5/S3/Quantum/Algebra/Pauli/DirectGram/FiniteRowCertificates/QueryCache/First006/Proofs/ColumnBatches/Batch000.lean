/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/ColumnBatches/Batch000
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/ColumnBatches/Batch000.coefficient_0387_0000
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Entries007Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Entries009Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Entries010Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.MapsAndSupport022
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Ordered022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First022.Pairs022Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Entries023Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Entries025Part02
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Ordered036Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.Scalars036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First037.Ordered037Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First038.Ordered038Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First039.Ordered039Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Ordered049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Entries050Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.Ordered050Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Pairs065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0387_0000 :
    rowColumnCheck integerGrams directData pair0387 0 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair0000
    0 pair_query0000.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair0000
    23865452385123749400000000000 0 1
    (13135302069803622023860130040 + (-37000754454927371423860130040))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair0000
      6 6 0 0 13135302069803622023860130040
      (-37000754454927371423860130040)
      pair_query0387.permutations pair_query0000.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair0000
        387 0 0 0 6 0 67
        1 1 13135302069803622023860130040 13135302069803622023860130040
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query0000
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0402 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 0 6
        140 2 17 0 28
        1 1 (-37000754454927371423860130040) (-37000754454927371423860130040) IntegerQuarticData.mixed2
        ordered_query0402 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0476 (by decide +kernel))
  · exact scalar065_00

theorem coefficient_0387_0067 :
    rowColumnCheck integerGrams directData pair0387 67 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair0067
    67 pair_query0067.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair0067
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair0067
      6 6 1 1 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0387.permutations pair_query0067.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair0067
        387 67 0 0 6 1 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query0067
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0403 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 1 6
        132 2 18 9 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0403 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0387_0133 :
    rowColumnCheck integerGrams directData pair0387 133 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair0133
    133 pair_query0133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair0133
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair0133
      6 6 2 2 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0387.permutations pair_query0133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair0133
        387 133 0 0 6 2 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query0133
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0404 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 2 6
        4 1 12 2 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0404 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0482 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0387_0198 :
    rowColumnCheck integerGrams directData pair0387 198 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair0198
    198 pair_query0198.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair0198
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair0198
      6 6 3 3 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0387.permutations pair_query0198.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair0198
        387 198 0 0 6 3 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query0198
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0405 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 3 6
        12 2 18 9 28
        1 1 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0405 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0513 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0387_0262 :
    rowColumnCheck integerGrams directData pair0387 262 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair0262
    262 pair_query0262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair0262
    23865452385123749400000000000 0 1
    ((-16854584232044305223091208440) + (-7010868153079444176908791560))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair0262
      6 6 4 4 (-16854584232044305223091208440)
      (-7010868153079444176908791560)
      pair_query0387.permutations pair_query0262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair0262
        387 262 0 0 6 4 67
        1 1 (-16854584232044305223091208440) (-16854584232044305223091208440)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query0262
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0406 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 4 6
        136 1 11 1 40
        1 1 (-7010868153079444176908791560) (-7010868153079444176908791560) IntegerQuarticData.mixed1
        ordered_query0406 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0441 (by decide +kernel))
  · exact scalar065_05

theorem coefficient_0387_0325 :
    rowColumnCheck integerGrams directData pair0387 325 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair0325
    325 pair_query0325.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair0325
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair0325
      6 6 5 5 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0387.permutations pair_query0325.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair0325
        387 325 0 0 6 5 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query0325
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0407 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 5 6
        128 1 21 31 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query0407 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0871 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_0387_0387 :
    rowColumnCheck integerGrams directData pair0387 387 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair0387
    387 pair_query0387.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair0387
    23865452385123749400000000000 8 1
    (128695636848020381690104523970 + 38362529847845864109895476030)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair0387
      6 6 6 6 128695636848020381690104523970
      38362529847845864109895476030
      pair_query0387.permutations pair_query0387.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair0387
        387 387 0 0 6 6 67
        1 1 128695636848020381690104523970 128695636848020381690104523970
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query0387
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0408 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 6 6
        0 0 6 6 67
        1 1 38362529847845864109895476030 38362529847845864109895476030 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0408 (by decide +kernel))
  · exact scalar065_09

theorem coefficient_0387_0448 :
    rowColumnCheck integerGrams directData pair0387 448 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair0448
    448 pair_query0448.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair0448
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair0448
      6 6 7 7 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0387.permutations pair_query0448.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair0448
        387 448 0 0 6 7 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query0448
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0409 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 7 6
        8 1 21 31 40
        1 1 (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query0409 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0871 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_0387_0508 :
    rowColumnCheck integerGrams directData pair0387 508 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair0508
    508 pair_query0508.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair0508
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair0508
      6 6 8 8 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0387.permutations pair_query0508.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair0508
        387 508 0 0 6 8 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query0508
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0410 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 8 6
        200 2 25 20 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0410 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0720 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0387_0567 :
    rowColumnCheck integerGrams directData pair0387 567 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair0567
    567 pair_query0567.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair0567
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair0567
      6 6 9 9 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query0387.permutations pair_query0567.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair0567
        387 567 0 0 6 9 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query0567
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 9 6
        192 2 26 23 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query0411 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_0387_0625 :
    rowColumnCheck integerGrams directData pair0387 625 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair0625
    625 pair_query0625.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair0625
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair0625
      6 6 10 10 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0387.permutations pair_query0625.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair0625
        387 625 0 0 6 10 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query0625
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 10 6
        64 1 32 22 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query0412 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1302 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_0387_0682 :
    rowColumnCheck integerGrams directData pair0387 682 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair0682
    682 pair_query0682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair0682
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair0682
      6 6 11 11 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query0387.permutations pair_query0682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair0682
        387 682 0 0 6 11 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query0682
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 11 6
        72 2 26 23 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query0413 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0751 (by decide +kernel))
  · exact scalar065_07

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0387_0738 :
    rowColumnCheck integerGrams directData pair0387 738 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair0738
    738 pair_query0738.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair0738
    23865452385123749400000000000 0 (-1)
    (4303256926187669454648550998 + 19562195458936079945351449002)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair0738
      6 6 12 12 4303256926187669454648550998
      19562195458936079945351449002
      pair_query0387.permutations pair_query0738.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair0738
        387 738 0 0 6 12 67
        1 1 4303256926187669454648550998 4303256926187669454648550998
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query0738
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 12 6
        204 2 21 24 28
        (-1) (-1) 19562195458936079945351449002 19562195458936079945351449002 IntegerQuarticData.mixed2
        ordered_query0414 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0612 (by decide +kernel))
  · exact scalar065_03

theorem coefficient_0387_0793 :
    rowColumnCheck integerGrams directData pair0387 793 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair0793
    793 pair_query0793.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair0793
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair0793
      6 6 13 13 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query0387.permutations pair_query0793.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair0793
        387 793 0 0 6 13 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query0793
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 13 6
        196 2 22 27 28
        1 1 (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query0415 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_0387_0847 :
    rowColumnCheck integerGrams directData pair0387 847 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair0847
    847 pair_query0847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair0847
    23865452385123749400000000000 0 (-1)
    (82559150183102409725700246840 + (-58693697797978660325700246840))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair0847
      6 6 14 14 82559150183102409725700246840
      (-58693697797978660325700246840)
      pair_query0387.permutations pair_query0847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair0847
        387 847 0 0 6 14 67
        1 1 82559150183102409725700246840 82559150183102409725700246840
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query0847
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0416 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 14 6
        68 1 22 32 40
        (-1) (-1) (-58693697797978660325700246840) (-58693697797978660325700246840) IntegerQuarticData.mixed1
        ordered_query0416 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0912 (by decide +kernel))
  · exact scalar065_08

theorem coefficient_0387_0900 :
    rowColumnCheck integerGrams directData pair0387 900 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair0900
    900 pair_query0900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair0900
    23865452385123749400000000000 0 1
    (39197107181384291342738126592 + (-63062559566508040742738126592))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair0900
      6 6 15 15 39197107181384291342738126592
      (-63062559566508040742738126592)
      pair_query0387.permutations pair_query0900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair0900
        387 900 0 0 6 15 67
        1 1 39197107181384291342738126592 39197107181384291342738126592
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query0900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 15 6
        76 2 22 27 28
        (-1) (-1) (-63062559566508040742738126592) (-63062559566508040742738126592) IntegerQuarticData.mixed2
        ordered_query0417 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0643 (by decide +kernel))
  · exact scalar065_07

theorem coefficient_0387_0952 :
    rowColumnCheck integerGrams directData pair0387 952 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair0952
    952 pair_query0952.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair0952
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair0952
      6 6 16 16 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0387.permutations pair_query0952.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair0952
        387 952 0 0 6 16 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query0952
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 16 16 6
        142 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0418 ordered_query1078
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0387_1003 :
    rowColumnCheck integerGrams directData pair0387 1003 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1003
    1003 pair_query1003.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1003
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1003
      6 6 17 17 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1003.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1003
        387 1003 0 0 6 17 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1003
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 17 17 6
        134 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0419 ordered_query1145
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_1053 :
    rowColumnCheck integerGrams directData pair0387 1053 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1053
    1053 pair_query1053.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1053
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1053
      6 6 18 18 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0387.permutations pair_query1053.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1053
        387 1053 0 0 6 18 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1053
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0420 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 18 6
        6 2 3 12 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0420 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0096 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0387_1102 :
    rowColumnCheck integerGrams directData pair0387 1102 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1102
    1102 pair_query1102.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1102
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1102
      6 6 19 19 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1102.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1102
        387 1102 0 0 6 19 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1102
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0421 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 19 19 6
        14 3 3 10 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0421 ordered_query1279
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_1150 :
    rowColumnCheck integerGrams directData pair0387 1150 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1150
    1150 pair_query1150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1150
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1150
      6 6 20 20 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0387.permutations pair_query1150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1150
        387 1150 0 0 6 20 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1150
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0422 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 20 6
        138 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0422 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0387_1197 :
    rowColumnCheck integerGrams directData pair0387 1197 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1197
    1197 pair_query1197.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1197
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1197
      6 6 21 21 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1197.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1197
        387 1197 0 0 6 21 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1197
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0423 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 21 21 6
        202 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0423 ordered_query1413
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_1243 :
    rowColumnCheck integerGrams directData pair0387 1243 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1243
    1243 pair_query1243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1243
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1243
      6 6 22 22 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1243
        387 1243 0 0 6 22 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1243
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0424 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 22 22 6
        206 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0424 ordered_query1480
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_1288 :
    rowColumnCheck integerGrams directData pair0387 1288 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1288
    1288 pair_query1288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1288
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1288
      6 6 23 23 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0387.permutations pair_query1288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1288
        387 1288 0 0 6 23 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1288
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0425 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 23 23 6
        174 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0425 ordered_query1547
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0387_1332 :
    rowColumnCheck integerGrams directData pair0387 1332 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1332
    1332 pair_query1332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1332
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1332
      6 6 24 24 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1332
        387 1332 0 0 6 24 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1332
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0426 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 24 24 6
        166 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0426 ordered_query1614
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_1375 :
    rowColumnCheck integerGrams directData pair0387 1375 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1375
    1375 pair_query1375.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1375
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1375
      6 6 25 25 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0387.permutations pair_query1375.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1375
        387 1375 0 0 6 25 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1375
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 25 6
        38 2 3 12 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0427 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0096 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0387_1417 :
    rowColumnCheck integerGrams directData pair0387 1417 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1417
    1417 pair_query1417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1417
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1417
      6 6 26 26 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1417
        387 1417 0 0 6 26 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1417
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0428 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 26 26 6
        46 3 3 10 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0428 ordered_query1748
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_1458 :
    rowColumnCheck integerGrams directData pair0387 1458 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1458
    1458 pair_query1458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1458
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1458
      6 6 27 27 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0387.permutations pair_query1458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1458
        387 1458 0 0 6 27 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1458
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0429 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 27 6
        170 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0429 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0387_1498 :
    rowColumnCheck integerGrams directData pair0387 1498 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1498
    1498 pair_query1498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1498
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1498
      6 6 28 28 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1498
        387 1498 0 0 6 28 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1498
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 28 28 6
        234 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0430 ordered_query1882
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_1537 :
    rowColumnCheck integerGrams directData pair0387 1537 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1537
    1537 pair_query1537.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1537
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1537
      6 6 29 29 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1537.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1537
        387 1537 0 0 6 29 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1537
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0431 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 29 29 6
        238 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0431 ordered_query1949
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_1575 :
    rowColumnCheck integerGrams directData pair0387 1575 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1575
    1575 pair_query1575.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1575
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1575
      6 6 30 30 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0387.permutations pair_query1575.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1575
        387 1575 0 0 6 30 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1575
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 30 30 6
        172 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0432 ordered_query2016
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0387_1612 :
    rowColumnCheck integerGrams directData pair0387 1612 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1612
    1612 pair_query1612.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1612
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1612
      6 6 31 31 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1612.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1612
        387 1612 0 0 6 31 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1612
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 31 31 6
        164 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0433 ordered_query2083
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_1648 :
    rowColumnCheck integerGrams directData pair0387 1648 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1648
    1648 pair_query1648.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1648
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1648
      6 6 32 32 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0387.permutations pair_query1648.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1648
        387 1648 0 0 6 32 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1648
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 32 6
        36 2 3 12 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0434 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0096 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0387_1683 :
    rowColumnCheck integerGrams directData pair0387 1683 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1683
    1683 pair_query1683.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1683
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1683
      6 6 33 33 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1683.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1683
        387 1683 0 0 6 33 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1683
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 33 33 6
        44 3 3 10 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0435 ordered_query2217
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_1717 :
    rowColumnCheck integerGrams directData pair0387 1717 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1717
    1717 pair_query1717.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1717
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1717
      6 6 34 34 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0387.permutations pair_query1717.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1717
        387 1717 0 0 6 34 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1717
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 34 6
        168 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0436 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0387_1750 :
    rowColumnCheck integerGrams directData pair0387 1750 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1750
    1750 pair_query1750.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1750
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1750
      6 6 35 35 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1750.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1750
        387 1750 0 0 6 35 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1750
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0437 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 35 35 6
        232 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0437 ordered_query2351
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0387_1782 :
    rowColumnCheck integerGrams directData pair0387 1782 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1782
    1782 pair_query1782.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1782
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1782
      6 6 36 36 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1782.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1782
        387 1782 0 0 6 36 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1782
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 36 36 6
        236 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0438 ordered_query2418
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_1813 :
    rowColumnCheck integerGrams directData pair0387 1813 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1813
    1813 pair_query1813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1813
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1813
      6 6 37 37 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0387.permutations pair_query1813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1813
        387 1813 0 0 6 37 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1813
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 37 37 6
        141 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0439 ordered_query2485
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0387_1843 :
    rowColumnCheck integerGrams directData pair0387 1843 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1843
    1843 pair_query1843.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1843
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1843
      6 6 38 38 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1843.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1843
        387 1843 0 0 6 38 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1843
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0440 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 38 38 6
        133 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0440 ordered_query2552
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_1872 :
    rowColumnCheck integerGrams directData pair0387 1872 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1872
    1872 pair_query1872.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1872
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1872
      6 6 39 39 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0387.permutations pair_query1872.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1872
        387 1872 0 0 6 39 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1872
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 39 6
        5 2 3 12 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0441 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0096 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0387_1900 :
    rowColumnCheck integerGrams directData pair0387 1900 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1900
    1900 pair_query1900.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1900
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1900
      6 6 40 40 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1900.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1900
        387 1900 0 0 6 40 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1900
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 40 40 6
        13 3 3 10 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0442 ordered_query2686
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_1927 :
    rowColumnCheck integerGrams directData pair0387 1927 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1927
    1927 pair_query1927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1927
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1927
      6 6 41 41 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0387.permutations pair_query1927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1927
        387 1927 0 0 6 41 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1927
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 41 6
        137 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0443 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0387_1953 :
    rowColumnCheck integerGrams directData pair0387 1953 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1953
    1953 pair_query1953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1953
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1953
      6 6 42 42 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1953
        387 1953 0 0 6 42 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1953
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 42 42 6
        201 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0444 ordered_query2820
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_1978 :
    rowColumnCheck integerGrams directData pair0387 1978 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair1978
    1978 pair_query1978.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair1978
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair1978
      6 6 43 43 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query1978.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair1978
        387 1978 0 0 6 43 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query1978
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 43 43 6
        205 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0445 ordered_query2887
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_2002 :
    rowColumnCheck integerGrams directData pair0387 2002 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2002
    2002 pair_query2002.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2002
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2002
      6 6 44 44 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0387.permutations pair_query2002.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2002
        387 2002 0 0 6 44 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2002
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0446 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 44 44 6
        143 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0446 ordered_query2954
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0387_2025 :
    rowColumnCheck integerGrams directData pair0387 2025 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2025
    2025 pair_query2025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2025
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2025
      6 6 45 45 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0387.permutations pair_query2025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2025
        387 2025 0 0 6 45 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2025
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 45 45 6
        175 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0447 ordered_query3021
        mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0387_2047 :
    rowColumnCheck integerGrams directData pair0387 2047 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2047
    2047 pair_query2047.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2047
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2047
      6 6 46 46 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0387.permutations pair_query2047.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2047
        387 2047 0 0 6 46 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2047
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0448 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 46 46 6
        173 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0448 ordered_query3088
        mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0387_2068 :
    rowColumnCheck integerGrams directData pair0387 2068 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2068
    2068 pair_query2068.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2068
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2068
      6 6 47 47 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0387.permutations pair_query2068.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2068
        387 2068 0 0 6 47 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2068
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0449 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 47 47 6
        157 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0449 ordered_query3155
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0387_2088 :
    rowColumnCheck integerGrams directData pair0387 2088 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2088
    2088 pair_query2088.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2088
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2088
      6 6 48 48 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query2088.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2088
        387 2088 0 0 6 48 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2088
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0450 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 48 48 6
        149 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0450 ordered_query3222
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_2107 :
    rowColumnCheck integerGrams directData pair0387 2107 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2107
    2107 pair_query2107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2107
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2107
      6 6 49 49 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0387.permutations pair_query2107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2107
        387 2107 0 0 6 49 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2107
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0451 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 49 6
        21 2 3 12 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0451 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0096 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0387_2125 :
    rowColumnCheck integerGrams directData pair0387 2125 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2125
    2125 pair_query2125.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2125
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2125
      6 6 50 50 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query2125.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2125
        387 2125 0 0 6 50 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2125
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0452 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 50 50 6
        29 3 3 10 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0452 ordered_query3356
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_2142 :
    rowColumnCheck integerGrams directData pair0387 2142 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2142
    2142 pair_query2142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2142
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2142
      6 6 51 51 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0387.permutations pair_query2142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2142
        387 2142 0 0 6 51 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2142
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0453 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 51 6
        153 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0453 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0387_2158 :
    rowColumnCheck integerGrams directData pair0387 2158 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2158
    2158 pair_query2158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2158
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2158
      6 6 52 52 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query2158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2158
        387 2158 0 0 6 52 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2158
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0454 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 52 52 6
        217 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0454 ordered_query3490
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_2173 :
    rowColumnCheck integerGrams directData pair0387 2173 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2173
    2173 pair_query2173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2173
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2173
      6 6 53 53 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query2173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2173
        387 2173 0 0 6 53 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2173
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0455 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 53 53 6
        221 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0455 ordered_query3557
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_2187 :
    rowColumnCheck integerGrams directData pair0387 2187 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2187
    2187 pair_query2187.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2187
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2187
      6 6 54 54 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0387.permutations pair_query2187.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2187
        387 2187 0 0 6 54 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2187
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0456 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 54 54 6
        159 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0456 ordered_query3624
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0387_2200 :
    rowColumnCheck integerGrams directData pair0387 2200 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2200
    2200 pair_query2200.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2200
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2200
      6 6 55 55 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0387.permutations pair_query2200.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2200
        387 2200 0 0 6 55 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2200
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0457 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 55 55 6
        191 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0457 ordered_query3691
        mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0387_2212 :
    rowColumnCheck integerGrams directData pair0387 2212 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2212
    2212 pair_query2212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2212
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2212
      6 6 56 56 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0387.permutations pair_query2212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2212
        387 2212 0 0 6 56 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2212
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 56 56 6
        189 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0458 ordered_query3758
        mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0387_2223 :
    rowColumnCheck integerGrams directData pair0387 2223 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2223
    2223 pair_query2223.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2223
    23865452385123749400000000000 0 1
    ((-22596649537073965536140717760) + (-1268802848049783863859282240))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2223
      6 6 57 57 (-22596649537073965536140717760)
      (-1268802848049783863859282240)
      pair_query0387.permutations pair_query2223.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2223
        387 2223 0 0 6 57 67
        1 1 (-22596649537073965536140717760) (-22596649537073965536140717760)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2223
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0459 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 57 57 6
        156 3 2 7 18
        1 1 (-1268802848049783863859282240) (-1268802848049783863859282240) IntegerQuarticData.mixed3
        ordered_query0459 ordered_query3825
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0043 (by decide +kernel))
  · exact scalar065_01

theorem coefficient_0387_2233 :
    rowColumnCheck integerGrams directData pair0387 2233 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2233
    2233 pair_query2233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2233
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2233
      6 6 58 58 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query2233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2233
        387 2233 0 0 6 58 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2233
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0460 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 58 58 6
        148 3 3 10 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0460 ordered_query3892
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_2242 :
    rowColumnCheck integerGrams directData pair0387 2242 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2242
    2242 pair_query2242.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2242
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2242
      6 6 59 59 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0387.permutations pair_query2242.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2242
        387 2242 0 0 6 59 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2242
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0461 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 59 6
        20 2 3 12 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0461 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0096 (by decide +kernel))
  · exact scalar065_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0387_2250 :
    rowColumnCheck integerGrams directData pair0387 2250 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2250
    2250 pair_query2250.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2250
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2250
      6 6 60 60 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query2250.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2250
        387 2250 0 0 6 60 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2250
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0462 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 60 60 6
        28 3 3 10 18
        1 1 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0462 ordered_query4026
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0064 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_2257 :
    rowColumnCheck integerGrams directData pair0387 2257 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2257
    2257 pair_query2257.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2257
    23865452385123749400000000000 0 1
    ((-10867230747734739837421549860) + (-12998221637389009562578450140))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2257
      6 6 61 61 (-10867230747734739837421549860)
      (-12998221637389009562578450140)
      pair_query0387.permutations pair_query2257.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2257
        387 2257 0 0 6 61 67
        1 1 (-10867230747734739837421549860) (-10867230747734739837421549860)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2257
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0463 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 61 61 6
        152 2 2 11 28
        1 1 (-12998221637389009562578450140) (-12998221637389009562578450140) IntegerQuarticData.mixed2
        ordered_query0463 ordered_query4093
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0067 (by decide +kernel))
  · exact scalar065_06

theorem coefficient_0387_2263 :
    rowColumnCheck integerGrams directData pair0387 2263 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2263
    2263 pair_query2263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2263
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2263
      6 6 62 62 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query2263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2263
        387 2263 0 0 6 62 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2263
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0464 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 62 62 6
        216 3 6 12 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0464 ordered_query4160
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0120 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_2268 :
    rowColumnCheck integerGrams directData pair0387 2268 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2268
    2268 pair_query2268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2268
    23865452385123749400000000000 0 (-1)
    (234991000459037721666828060 + 23630461384664711678333171940)
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2268
      6 6 63 63 234991000459037721666828060
      23630461384664711678333171940
      pair_query0387.permutations pair_query2268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2268
        387 2268 0 0 6 63 67
        1 1 234991000459037721666828060 234991000459037721666828060
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2268
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0465 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 63 63 6
        220 3 5 13 18
        (-1) (-1) 23630461384664711678333171940 23630461384664711678333171940 IntegerQuarticData.mixed3
        ordered_query0465 ordered_query4227
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0103 (by decide +kernel))
  · exact scalar065_04

theorem coefficient_0387_2272 :
    rowColumnCheck integerGrams directData pair0387 2272 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2272
    2272 pair_query2272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2272
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2272
      6 6 64 64 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0387.permutations pair_query2272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2272
        387 2272 0 0 6 64 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2272
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0466 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 64 64 6
        158 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0466 ordered_query4294
        mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0387_2275 :
    rowColumnCheck integerGrams directData pair0387 2275 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2275
    2275 pair_query2275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2275
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2275
      6 6 65 65 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0387.permutations pair_query2275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2275
        387 2275 0 0 6 65 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2275
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 65 65 6
        190 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0467 ordered_query4361
        mixed_map190 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0387_2277 :
    rowColumnCheck integerGrams directData pair0387 2277 = true := by
  apply row_decoded_column integerGrams directData pair0387 pair2277
    2277 pair_query2277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0387 pair2277
    23865452385123749400000000000 0 1
    ((-18787818484838928552478771320) + (-5077633900284820847521228680))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_singleton_values integerGrams directData pair0387 pair2277
      6 6 66 66 (-18787818484838928552478771320)
      (-5077633900284820847521228680)
      pair_query0387.permutations pair_query2277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0387 pair2277
        387 2277 0 0 6 66 67
        1 1 (-18787818484838928552478771320) (-18787818484838928552478771320)
        _ _ IntegerQuarticData.holo0 pair_query0387 pair_query2277
        holo_map000 First066Data.first066_holo_dim First066Data.first066_holo_nums
        entry_holo0_0468 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 66 66 6
        188 4 0 5 6
        1 1 (-5077633900284820847521228680) (-5077633900284820847521228680) IntegerQuarticData.mixed4
        ordered_query0468 ordered_query4428
        First066Data.first066_mixed_map188 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0005 (by decide +kernel))
  · exact scalar065_02

theorem coefficient_0388_0001 :
    rowColumnCheck integerGrams directData pair0388 1 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair0001
    1 pair_query0001.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair0001
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair0001
      6 7 0 1 0
      0 0 0 0
      pair_query0388.permutations pair_query0001.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair0001
        388 1 8 1 11 0 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query0001
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0220 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 1 7
        140 2 17 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0402 ordered_query0074
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 0 7
        132 2 18 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0403 ordered_query0007
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 0 1 6
        132 2 17 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0469 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 1 0 6
        140 2 19 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0470 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0532 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0388_0134 :
    rowColumnCheck integerGrams directData pair0388 134 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair0134
    134 pair_query0134.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair0134
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair0134
      6 7 2 3 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0388.permutations pair_query0134.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair0134
        388 134 8 1 11 10 20
        1 1 (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query0134
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0230 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 3 7
        4 1 12 3 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0404 ordered_query0208
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0483 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 2 7
        12 2 18 8 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0405 ordered_query0141
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 2 3 6
        12 2 19 9 28
        1 1 (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0471 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0541 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 3 2 6
        4 1 13 2 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0472 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0522 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0388_0263 :
    rowColumnCheck integerGrams directData pair0388 263 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair0263
    263 pair_query0263.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair0263
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair0263
      6 7 4 5 0
      0 0 0 0
      pair_query0388.permutations pair_query0263.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair0263
        388 263 8 1 11 1 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query0263
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0221 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 5 7
        136 1 11 21 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query0342
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0461 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 4 7
        128 1 21 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query0275
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0841 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 4 5 6
        128 1 11 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0473 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0471 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 5 4 6
        136 1 31 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0474 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1241 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0388_0388 :
    rowColumnCheck integerGrams directData pair0388 388 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair0388
    388 pair_query0388.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair0388
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair0388
      6 7 6 7 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query0388.permutations pair_query0388.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair0388
        388 388 8 1 11 11 20
        1 1 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query0388
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0231 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 7 7
        0 0 6 7 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query0476
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0409 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 6 7
        8 1 21 21 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query0409
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0861 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 6 7 6
        8 1 31 31 40
        1 1 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query0475 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1271 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 7 6 6
        0 0 7 6 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query0476 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0475 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_0388_0509 :
    rowColumnCheck integerGrams directData pair0388 509 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair0509
    509 pair_query0509.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair0509
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair0509
      6 7 8 9 0
      0 0 0 0
      pair_query0388.permutations pair_query0509.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair0509
        388 509 8 1 11 2 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query0509
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0222 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 9 7
        200 2 25 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0410 ordered_query0610
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0722 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 8 7
        192 2 26 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0411 ordered_query0543
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0748 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 8 9 6
        192 2 25 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0477 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0723 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 9 8 6
        200 2 27 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0478 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0776 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0388_0626 :
    rowColumnCheck integerGrams directData pair0388 626 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair0626
    626 pair_query0626.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair0626
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair0626
      6 7 10 11 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query0388.permutations pair_query0626.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair0626
        388 626 8 1 11 12 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query0626
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 11 7
        64 1 32 23 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query0744
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 10 7
        72 2 26 22 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0413 ordered_query0677
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0750 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 10 11 6
        72 2 27 23 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0479 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0779 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 11 10 6
        64 1 33 22 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0480 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1342 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_0388_0739 :
    rowColumnCheck integerGrams directData pair0388 739 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair0739
    739 pair_query0739.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair0739
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair0739
      6 7 12 13 0
      0 0 0 0
      pair_query0388.permutations pair_query0739.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair0739
        388 739 8 1 11 3 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query0739
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 13 7
        204 2 21 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0414 ordered_query0878
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0614 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 12 7
        196 2 22 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0415 ordered_query0811
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0640 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 12 13 6
        196 2 21 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0481 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0615 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 13 12 6
        204 2 23 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0482 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0668 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0388_0848 :
    rowColumnCheck integerGrams directData pair0388 848 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair0848
    848 pair_query0848.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair0848
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair0848
      6 7 14 15 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query0388.permutations pair_query0848.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair0848
        388 848 8 1 11 13 20
        1 1 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query0848
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0233 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 15 7
        68 1 22 33 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query1012
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0913 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 14 7
        76 2 22 26 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0417 ordered_query0945
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0642 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 14 15 6
        76 2 23 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0483 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0671 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 15 14 6
        68 1 23 32 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0484 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0952 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_0388_0953 :
    rowColumnCheck integerGrams directData pair0388 953 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair0953
    953 pair_query0953.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair0953
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair0953
      6 7 16 17 0
      0 0 0 0
      pair_query0388.permutations pair_query0953.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair0953
        388 953 8 1 11 4 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query0953
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0224 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 16 17 7
        142 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0418 ordered_query1146
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 17 16 7
        134 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0419 ordered_query1079
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 16 17 6
        134 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0485 ordered_query1145
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 17 16 6
        142 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0486 ordered_query1078
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0388_1054 :
    rowColumnCheck integerGrams directData pair0388 1054 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair1054
    1054 pair_query1054.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair1054
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair1054
      6 7 18 19 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0388.permutations pair_query1054.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair1054
        388 1054 8 1 11 14 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query1054
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0234 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 19 7
        6 2 3 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0420 ordered_query1280
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 19 18 7
        14 3 3 9 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0421 ordered_query1213
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 18 19 6
        14 3 4 10 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0487 ordered_query1279
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 19 18 6
        6 2 4 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0488 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0124 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0388_1289 :
    rowColumnCheck integerGrams directData pair0388 1289 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair1289
    1289 pair_query1289.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair1289
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair1289
      6 7 23 24 0
      0 0 0 0
      pair_query0388.permutations pair_query1289.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair1289
        388 1289 8 1 11 5 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query1289
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0225 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 23 24 7
        174 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0425 ordered_query1615
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 24 23 7
        166 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0426 ordered_query1548
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 23 24 6
        166 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0492 ordered_query1614
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 24 23 6
        174 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0493 ordered_query1547
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0388_1376 :
    rowColumnCheck integerGrams directData pair0388 1376 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair1376
    1376 pair_query1376.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair1376
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair1376
      6 7 25 26 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0388.permutations pair_query1376.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair1376
        388 1376 8 1 11 15 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query1376
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0235 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 26 7
        38 2 3 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0427 ordered_query1749
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 26 25 7
        46 3 3 9 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0428 ordered_query1682
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 25 26 6
        46 3 4 10 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0494 ordered_query1748
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 26 25 6
        38 2 4 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0495 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0124 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0388_1576 :
    rowColumnCheck integerGrams directData pair0388 1576 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair1576
    1576 pair_query1576.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair1576
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair1576
      6 7 30 31 0
      0 0 0 0
      pair_query0388.permutations pair_query1576.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair1576
        388 1576 8 1 11 6 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query1576
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 30 31 7
        172 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0432 ordered_query2084
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 31 30 7
        164 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0433 ordered_query2017
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 30 31 6
        164 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0499 ordered_query2083
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 31 30 6
        172 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0500 ordered_query2016
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0388_1649 :
    rowColumnCheck integerGrams directData pair0388 1649 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair1649
    1649 pair_query1649.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair1649
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair1649
      6 7 32 33 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0388.permutations pair_query1649.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair1649
        388 1649 8 1 11 16 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query1649
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0236 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 33 7
        36 2 3 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0434 ordered_query2218
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 33 32 7
        44 3 3 9 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0435 ordered_query2151
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 32 33 6
        44 3 4 10 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0501 ordered_query2217
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 33 32 6
        36 2 4 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0502 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0124 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0388_1814 :
    rowColumnCheck integerGrams directData pair0388 1814 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair1814
    1814 pair_query1814.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair1814
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair1814
      6 7 37 38 0
      0 0 0 0
      pair_query0388.permutations pair_query1814.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair1814
        388 1814 8 1 11 7 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query1814
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0227 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 37 38 7
        141 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0439 ordered_query2553
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 38 37 7
        133 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0440 ordered_query2486
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 37 38 6
        133 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0506 ordered_query2552
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 38 37 6
        141 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0507 ordered_query2485
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0388_1873 :
    rowColumnCheck integerGrams directData pair0388 1873 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair1873
    1873 pair_query1873.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair1873
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair1873
      6 7 39 40 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0388.permutations pair_query1873.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair1873
        388 1873 8 1 11 17 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query1873
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0237 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 40 7
        5 2 3 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0441 ordered_query2687
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 40 39 7
        13 3 3 9 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0442 ordered_query2620
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 39 40 6
        13 3 4 10 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0508 ordered_query2686
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 40 39 6
        5 2 4 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0509 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0124 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0388_2069 :
    rowColumnCheck integerGrams directData pair0388 2069 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair2069
    2069 pair_query2069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair2069
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair2069
      6 7 47 48 0
      0 0 0 0
      pair_query0388.permutations pair_query2069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair2069
        388 2069 8 1 11 8 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query2069
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 47 48 7
        157 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0449 ordered_query3223
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 48 47 7
        149 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0450 ordered_query3156
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 47 48 6
        149 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0516 ordered_query3222
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 48 47 6
        157 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0517 ordered_query3155
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0388_2108 :
    rowColumnCheck integerGrams directData pair0388 2108 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair2108
    2108 pair_query2108.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair2108
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair2108
      6 7 49 50 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0388.permutations pair_query2108.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair2108
        388 2108 8 1 11 18 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query2108
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0238 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 50 7
        21 2 3 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0451 ordered_query3357
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 50 49 7
        29 3 3 9 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0452 ordered_query3290
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 49 50 6
        29 3 4 10 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0518 ordered_query3356
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 50 49 6
        21 2 4 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0519 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0124 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0388_2224 :
    rowColumnCheck integerGrams directData pair0388 2224 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair2224
    2224 pair_query2224.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair2224
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair2224
      6 7 57 58 0
      0 0 0 0
      pair_query0388.permutations pair_query2224.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair2224
        388 2224 8 1 11 9 20
        1 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query2224
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 57 58 7
        156 3 2 9 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0459 ordered_query3893
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 58 57 7
        148 3 3 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0460 ordered_query3826
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 57 58 6
        148 3 2 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0526 ordered_query3892
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 58 57 6
        156 3 4 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0527 ordered_query3825
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0079 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0388_2243 :
    rowColumnCheck integerGrams directData pair0388 2243 = true := by
  apply row_decoded_column integerGrams directData pair0388 pair2243
    2243 pair_query2243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0388 pair2243
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0388 pair2243
      6 7 59 60 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0388.permutations pair_query2243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0388 pair2243
        388 2243 8 1 11 19 20
        1 1 (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0388 pair_query2243
        holo_map008 holo_dim1 holo_nums1
        entry_holo1_0239 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 60 7
        20 2 3 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0461 ordered_query4027
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 60 59 7
        28 3 3 9 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0462 ordered_query3960
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 59 60 6
        28 3 4 10 18
        1 1 (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0528 ordered_query4026
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 7 60 59 6
        20 2 4 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0529 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0124 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0389_0014 :
    rowColumnCheck integerGrams directData pair0389 14 = true := by
  apply row_decoded_column integerGrams directData pair0389 pair0014
    14 pair_query0014.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair0014
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0389 pair0014
      6 8 0 14 0
      0 0 0 0
      pair_query0389.permutations pair_query0014.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0389 pair0014
        389 14 200 2 10 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0389 pair_query0014
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0140 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 14 8
        140 2 17 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0402 ordered_query0946
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 0 8
        68 1 22 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query0008
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0880 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 0 14 6
        68 1 10 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0536 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 14 0 6
        140 2 20 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0550 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0560 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0389_0081 :
    rowColumnCheck integerGrams directData pair0389 81 = true := by
  apply row_decoded_column integerGrams directData pair0389 pair0081
    81 pair_query0081.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair0081
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0389 pair0081
      6 8 1 15 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query0389.permutations pair_query0081.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0389 pair0081
        389 81 200 2 10 8 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0389 pair_query0081
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0148 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 15 8
        132 2 18 25 28
        (-1) 1 (-34242231940427512342629963675) 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query0403 ordered_query1013
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 1 8
        76 2 22 1 28
        (-1) 1 (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0417 ordered_query0075
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 1 15 6
        76 2 10 27 28
        1 (-1) (-8754044484232528676503037730) 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0537 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 15 1 6
        132 2 20 9 28
        1 (-1) (-34243527198477718498674462165) 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0551 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_0389_0143 :
    rowColumnCheck integerGrams directData pair0389 143 = true := by
  apply row_decoded_column integerGrams directData pair0389 pair0143
    143 pair_query0143.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair0143
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0389 pair0143
      6 8 2 12 0
      0 0 0 0
      pair_query0389.permutations pair_query0143.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0389 pair0143
        389 143 200 2 10 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0389 pair_query0143
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0141 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 12 8
        4 1 12 30 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query0812
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0510 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 2 8
        204 2 21 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0414 ordered_query0142
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0589 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 2 12 6
        204 2 10 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0538 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 12 2 6
        4 1 20 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0548 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0802 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0389_0208 :
    rowColumnCheck integerGrams directData pair0389 208 = true := by
  apply row_decoded_column integerGrams directData pair0389 pair0208
    208 pair_query0208.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair0208
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0389 pair0208
      6 8 3 13 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query0389.permutations pair_query0208.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0389 pair0208
        389 208 200 2 10 9 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0389 pair_query0208
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0149 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 13 8
        12 2 18 25 28
        1 1 (-34242231940427512342629963675) (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query0405 ordered_query0879
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0529 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 3 8
        196 2 22 1 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0415 ordered_query0209
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0617 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 3 13 6
        196 2 10 27 28
        1 1 (-8754044484232528676503037730) (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0539 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 13 3 6
        12 2 20 9 28
        1 1 (-34243527198477718498674462165) (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0549 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0569 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_0389_0268 :
    rowColumnCheck integerGrams directData pair0389 268 = true := by
  apply row_decoded_column integerGrams directData pair0389 pair0268
    268 pair_query0268.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair0268
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0389 pair0268
      6 8 4 10 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query0389.permutations pair_query0268.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0389 pair0268
        389 268 200 2 10 11 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0389 pair_query0268
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 10 8
        136 1 11 12 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query0678
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0452 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 4 8
        64 1 32 30 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0412 ordered_query0276
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1310 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 4 10 6
        64 1 20 22 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0540 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0822 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 10 4 6
        136 1 2 1 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0546 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0081 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_0389_0331 :
    rowColumnCheck integerGrams directData pair0389 331 = true := by
  apply row_decoded_column integerGrams directData pair0389 pair0331
    331 pair_query0331.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair0331
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0389 pair0331
      6 8 5 11 0
      0 0 0 0
      pair_query0389.permutations pair_query0331.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0389 pair0331
        389 331 200 2 10 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0389 pair_query0331
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0153 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 11 8
        128 1 21 12 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query0745
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0852 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 5 8
        72 2 26 25 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0413 ordered_query0343
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 5 11 6
        72 2 20 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0541 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 11 5 6
        128 1 2 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0547 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0111 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0389_0389 :
    rowColumnCheck integerGrams directData pair0389 389 = true := by
  apply row_decoded_column integerGrams directData pair0389 pair0389
    389 pair_query0389.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair0389
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0389 pair0389
      6 8 6 8 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query0389.permutations pair_query0389.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0389 pair0389
        389 389 200 2 10 10 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0389 pair_query0389
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0150 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 8 8
        0 0 6 8 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0408 ordered_query0544
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0410 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 6 8
        200 2 25 25 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query0410 ordered_query0410
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0725 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 6 8 6
        200 2 20 20 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0542 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0580 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 8 6 6
        0 0 8 6 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0544 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0542 (by decide +kernel))
  · exact scalar056_14

theorem coefficient_0389_0450 :
    rowColumnCheck integerGrams directData pair0389 450 = true := by
  apply row_decoded_column integerGrams directData pair0389 pair0450
    450 pair_query0450.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair0450
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0389 pair0450
      6 8 7 9 0
      0 0 0 0
      pair_query0389.permutations pair_query0450.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0389 pair0450
        389 450 200 2 10 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0389 pair_query0450
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0152 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 9 8
        8 1 21 12 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query0611
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0852 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 7 8
        192 2 26 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0411 ordered_query0477
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0753 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 7 9 6
        192 2 20 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0543 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0583 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 9 7 6
        8 1 2 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0545 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0111 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0389_1057 :
    rowColumnCheck integerGrams directData pair0389 1057 = true := by
  apply row_decoded_column integerGrams directData pair0389 pair1057
    1057 pair_query1057.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair1057
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0389 pair1057
      6 8 18 22 0
      0 0 0 0
      pair_query0389.permutations pair_query1057.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0389 pair1057
        389 1057 200 2 10 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0389 pair_query1057
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0142 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 22 8
        6 2 3 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0420 ordered_query1482
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 22 18 8
        206 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0424 ordered_query1214
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 18 22 6
        206 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0554 ordered_query1480
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 22 18 6
        6 2 8 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0558 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0236 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0389_1379 :
    rowColumnCheck integerGrams directData pair0389 1379 = true := by
  apply row_decoded_column integerGrams directData pair0389 pair1379
    1379 pair_query1379.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair1379
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0389 pair1379
      6 8 25 29 0
      0 0 0 0
      pair_query0389.permutations pair_query1379.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0389 pair1379
        389 1379 200 2 10 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0389 pair_query1379
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0143 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 29 8
        38 2 3 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0427 ordered_query1951
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 29 25 8
        238 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0431 ordered_query1683
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 25 29 6
        238 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0561 ordered_query1949
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 29 25 6
        38 2 8 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0565 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0236 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0389_1652 :
    rowColumnCheck integerGrams directData pair0389 1652 = true := by
  apply row_decoded_column integerGrams directData pair0389 pair1652
    1652 pair_query1652.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair1652
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0389 pair1652
      6 8 32 36 0
      0 0 0 0
      pair_query0389.permutations pair_query1652.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0389 pair1652
        389 1652 200 2 10 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0389 pair_query1652
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0144 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 36 8
        36 2 3 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0434 ordered_query2420
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 36 32 8
        236 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0438 ordered_query2152
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 32 36 6
        236 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0568 ordered_query2418
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 36 32 6
        36 2 8 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0572 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0236 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0389_1876 :
    rowColumnCheck integerGrams directData pair0389 1876 = true := by
  apply row_decoded_column integerGrams directData pair0389 pair1876
    1876 pair_query1876.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair1876
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0389 pair1876
      6 8 39 43 0
      0 0 0 0
      pair_query0389.permutations pair_query1876.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0389 pair1876
        389 1876 200 2 10 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0389 pair_query1876
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0145 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 43 8
        5 2 3 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0441 ordered_query2889
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 43 39 8
        205 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0445 ordered_query2621
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 39 43 6
        205 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0575 ordered_query2887
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 43 39 6
        5 2 8 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0579 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0236 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0389_2111 :
    rowColumnCheck integerGrams directData pair0389 2111 = true := by
  apply row_decoded_column integerGrams directData pair0389 pair2111
    2111 pair_query2111.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair2111
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0389 pair2111
      6 8 49 53 0
      0 0 0 0
      pair_query0389.permutations pair_query2111.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0389 pair2111
        389 2111 200 2 10 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0389 pair_query2111
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0146 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 53 8
        21 2 3 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0451 ordered_query3559
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 53 49 8
        221 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0455 ordered_query3291
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 49 53 6
        221 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0585 ordered_query3557
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 53 49 6
        21 2 8 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0589 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0236 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0389_2246 :
    rowColumnCheck integerGrams directData pair0389 2246 = true := by
  apply row_decoded_column integerGrams directData pair0389 pair2246
    2246 pair_query2246.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0389 pair2246
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0389 pair2246
      6 8 59 63 0
      0 0 0 0
      pair_query0389.permutations pair_query2246.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0389 pair2246
        389 2246 200 2 10 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0389 pair_query2246
        holo_map200 holo_dim2 holo_nums2
        entry_holo2_0147 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 63 8
        20 2 3 19 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0461 ordered_query4229
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0103 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 63 59 8
        220 3 5 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0465 ordered_query3961
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 59 63 6
        220 3 1 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0595 ordered_query4227
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 8 63 59 6
        20 2 8 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0599 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0236 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0390_0015 :
    rowColumnCheck integerGrams directData pair0390 15 = true := by
  apply row_decoded_column integerGrams directData pair0390 pair0015
    15 pair_query0015.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair0015
    23865452385123749400000000000 0 4
    ((-43959003320686355992444273920) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0390 pair0015
      6 9 0 15 (-43959003320686355992444273920)
      (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520)
      pair_query0390.permutations pair_query0015.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0390 pair0015
        390 15 192 2 13 0 14
        1 1 (-43959003320686355992444273920) (-43959003320686355992444273920)
        _ _ IntegerQuarticData.holo2 pair_query0390 pair_query0015
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 15 9
        140 2 17 27 28
        1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query0402 ordered_query1014
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 0 9
        76 2 22 0 28
        (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query0417 ordered_query0009
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 0 15 6
        76 2 17 27 28
        1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query0603 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 15 0 6
        140 2 22 0 28
        (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query0618 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
  · exact scalar056_10

theorem coefficient_0390_0080 :
    rowColumnCheck integerGrams directData pair0390 80 = true := by
  apply row_decoded_column integerGrams directData pair0390 pair0080
    80 pair_query0080.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair0080
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0390 pair0080
      6 9 1 14 0
      0 0 0 0
      pair_query0390.permutations pair_query0080.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0390 pair0080
        390 80 192 2 13 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0390 pair_query0080
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 14 9
        132 2 18 26 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0403 ordered_query0947
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0530 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 1 9
        68 1 22 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query0076
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0881 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 1 14 6
        68 1 11 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0604 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0472 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 14 1 6
        132 2 23 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0617 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0653 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0390_0144 :
    rowColumnCheck integerGrams directData pair0390 144 = true := by
  apply row_decoded_column integerGrams directData pair0390 pair0144
    144 pair_query0144.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair0144
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0390 pair0144
      6 9 2 13 0
      0 0 0 0
      pair_query0390.permutations pair_query0144.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0390 pair0144
        390 144 192 2 13 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0390 pair_query0144
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 13 9
        4 1 12 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query0880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0511 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 2 9
        196 2 22 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0415 ordered_query0143
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0624 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 2 13 6
        196 2 19 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0605 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 13 2 6
        4 1 21 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0616 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0842 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0390_0207 :
    rowColumnCheck integerGrams directData pair0390 207 = true := by
  apply row_decoded_column integerGrams directData pair0390 pair0207
    207 pair_query0207.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair0207
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0390 pair0207
      6 9 3 12 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0390.permutations pair_query0207.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0390 pair0207
        390 207 192 2 13 1 14
        1 1 (-48757056057902854962638029692) (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0390 pair_query0207
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 12 9
        12 2 18 24 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0405 ordered_query0813
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 3 9
        204 2 21 9 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0414 ordered_query0210
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0597 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 3 12 6
        204 2 18 24 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0606 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 12 3 6
        12 2 21 9 28
        1 1 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0615 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0597 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0390_0269 :
    rowColumnCheck integerGrams directData pair0390 269 = true := by
  apply row_decoded_column integerGrams directData pair0390 pair0269
    269 pair_query0269.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair0269
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0390 pair0269
      6 9 4 11 0
      0 0 0 0
      pair_query0390.permutations pair_query0269.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0390 pair0269
        390 269 192 2 13 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0390 pair_query0269
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 11 9
        136 1 11 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query0746
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0472 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 4 9
        72 2 26 24 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0413 ordered_query0277
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 4 11 6
        72 2 21 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0607 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 11 4 6
        136 1 22 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0614 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0881 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0390_0330 :
    rowColumnCheck integerGrams directData pair0390 330 = true := by
  apply row_decoded_column integerGrams directData pair0390 pair0330
    330 pair_query0330.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair0330
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0390 pair0330
      6 9 5 10 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query0390.permutations pair_query0330.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0390 pair0330
        390 330 192 2 13 12 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query0390 pair_query0330
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 10 9
        128 1 21 22 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0407 ordered_query0679
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0862 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 5 9
        64 1 32 31 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0412 ordered_query0344
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1311 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 5 10 6
        64 1 21 22 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0608 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0862 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 10 5 6
        128 1 32 31 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0613 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1311 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_0390_0390 :
    rowColumnCheck integerGrams directData pair0390 390 = true := by
  apply row_decoded_column integerGrams directData pair0390 pair0390
    390 pair_query0390.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair0390
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0390 pair0390
      6 9 6 9 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query0390.permutations pair_query0390.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0390 pair0390
        390 390 192 2 13 13 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query0390 pair_query0390
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 9 9
        0 0 6 9 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query0612
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0411 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 6 9
        192 2 26 26 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query0411 ordered_query0411
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 6 9 6
        192 2 23 23 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query0609 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 9 6 6
        0 0 9 6 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query0612 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0609 (by decide +kernel))
  · exact scalar056_15

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0390_0449 :
    rowColumnCheck integerGrams directData pair0390 449 = true := by
  apply row_decoded_column integerGrams directData pair0390 pair0449
    449 pair_query0449.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair0449
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0390 pair0449
      6 9 7 8 0
      0 0 0 0
      pair_query0390.permutations pair_query0449.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0390 pair0449
        390 449 192 2 13 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0390 pair_query0449
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 8 9
        8 1 21 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query0545
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0842 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 7 9
        200 2 25 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0410 ordered_query0478
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 7 8 6
        200 2 22 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0610 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 8 7 6
        8 1 12 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0611 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0511 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0390_1105 :
    rowColumnCheck integerGrams directData pair0390 1105 = true := by
  apply row_decoded_column integerGrams directData pair0390 pair1105
    1105 pair_query1105.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair1105
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0390 pair1105
      6 9 19 22 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0390.permutations pair_query1105.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0390 pair1105
        390 1105 192 2 13 2 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0390 pair_query1105
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 19 22 9
        14 3 3 13 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0421 ordered_query1483
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 22 19 9
        206 3 5 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0424 ordered_query1282
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 19 22 6
        206 3 3 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0622 ordered_query1480
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 22 19 6
        14 3 5 10 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0625 ordered_query1279
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0390_1420 :
    rowColumnCheck integerGrams directData pair0390 1420 = true := by
  apply row_decoded_column integerGrams directData pair0390 pair1420
    1420 pair_query1420.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair1420
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0390 pair1420
      6 9 26 29 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0390.permutations pair_query1420.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0390 pair1420
        390 1420 192 2 13 3 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0390 pair_query1420
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 26 29 9
        46 3 3 13 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0428 ordered_query1952
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 29 26 9
        238 3 5 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0431 ordered_query1751
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 26 29 6
        238 3 3 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0629 ordered_query1949
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 29 26 6
        46 3 5 10 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0632 ordered_query1748
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0390_1686 :
    rowColumnCheck integerGrams directData pair0390 1686 = true := by
  apply row_decoded_column integerGrams directData pair0390 pair1686
    1686 pair_query1686.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair1686
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0390 pair1686
      6 9 33 36 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0390.permutations pair_query1686.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0390 pair1686
        390 1686 192 2 13 4 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0390 pair_query1686
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 33 36 9
        44 3 3 13 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0435 ordered_query2421
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 36 33 9
        236 3 5 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0438 ordered_query2220
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 33 36 6
        236 3 3 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0636 ordered_query2418
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 36 33 6
        44 3 5 10 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0639 ordered_query2217
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0390_1903 :
    rowColumnCheck integerGrams directData pair0390 1903 = true := by
  apply row_decoded_column integerGrams directData pair0390 pair1903
    1903 pair_query1903.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair1903
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0390 pair1903
      6 9 40 43 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0390.permutations pair_query1903.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0390 pair1903
        390 1903 192 2 13 5 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0390 pair_query1903
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 40 43 9
        13 3 3 13 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0442 ordered_query2890
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 43 40 9
        205 3 5 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0445 ordered_query2689
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 40 43 6
        205 3 3 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0643 ordered_query2887
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 43 40 6
        13 3 5 10 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0646 ordered_query2686
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0390_2128 :
    rowColumnCheck integerGrams directData pair0390 2128 = true := by
  apply row_decoded_column integerGrams directData pair0390 pair2128
    2128 pair_query2128.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair2128
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0390 pair2128
      6 9 50 53 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0390.permutations pair_query2128.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0390 pair2128
        390 2128 192 2 13 6 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0390 pair_query2128
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 50 53 9
        29 3 3 13 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0452 ordered_query3560
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 53 50 9
        221 3 5 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0455 ordered_query3359
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 50 53 6
        221 3 3 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0653 ordered_query3557
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 53 50 6
        29 3 5 10 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0656 ordered_query3356
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0390_2253 :
    rowColumnCheck integerGrams directData pair0390 2253 = true := by
  apply row_decoded_column integerGrams directData pair0390 pair2253
    2253 pair_query2253.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0390 pair2253
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0390 pair2253
      6 9 60 63 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0390.permutations pair_query2253.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0390 pair2253
        390 2253 192 2 13 7 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0390 pair_query2253
        holo_map192 holo_dim2 holo_nums2
        entry_holo2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 60 63 9
        28 3 3 13 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0462 ordered_query4230
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 63 60 9
        220 3 5 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0465 ordered_query4029
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 60 63 6
        220 3 3 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0663 ordered_query4227
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 9 63 60 6
        28 3 5 10 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0666 ordered_query4026
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0391_0012 :
    rowColumnCheck integerGrams directData pair0391 12 = true := by
  apply row_decoded_column integerGrams directData pair0391 pair0012
    12 pair_query0012.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair0012
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0391 pair0012
      6 10 0 12 0
      0 0 0 0
      pair_query0391.permutations pair_query0012.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0391 pair0012
        391 12 64 1 12 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0391 pair_query0012
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 12 10
        140 2 17 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0402 ordered_query0814
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 0 10
        204 2 21 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0414 ordered_query0010
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0588 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 0 12 6
        204 2 17 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0670 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 12 0 6
        140 2 21 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0682 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0588 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0391_0079 :
    rowColumnCheck integerGrams directData pair0391 79 = true := by
  apply row_decoded_column integerGrams directData pair0391 pair0079
    79 pair_query0079.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair0079
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0391 pair0079
      6 10 1 13 0
      0 0 0 0
      pair_query0391.permutations pair_query0079.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0391 pair0079
        391 79 64 1 12 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0391 pair_query0079
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 13 10
        132 2 18 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0403 ordered_query0881
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 1 10
        196 2 22 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0415 ordered_query0077
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 1 13 6
        196 2 18 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0671 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 13 1 6
        132 2 22 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0683 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0391_0145 :
    rowColumnCheck integerGrams directData pair0391 145 = true := by
  apply row_decoded_column integerGrams directData pair0391 pair0145
    145 pair_query0145.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair0145
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0391 pair0145
      6 10 2 14 0
      0 0 0 0
      pair_query0391.permutations pair_query0145.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0391 pair0145
        391 145 64 1 12 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0391 pair_query0145
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 14 10
        4 1 12 32 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query0948
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 2 10
        68 1 22 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query0144
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0882 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 2 14 6
        68 1 12 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0672 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0512 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 14 2 6
        4 1 22 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0684 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0882 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0391_0210 :
    rowColumnCheck integerGrams directData pair0391 210 = true := by
  apply row_decoded_column integerGrams directData pair0391 pair0210
    210 pair_query0210.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair0210
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0391 pair0210
      6 10 3 15 0
      0 0 0 0
      pair_query0391.permutations pair_query0210.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0391 pair0210
        391 210 64 1 12 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0391 pair_query0210
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 15 10
        12 2 18 27 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0405 ordered_query1015
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 3 10
        76 2 22 9 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0417 ordered_query0211
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 3 15 6
        76 2 18 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0673 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0531 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 15 3 6
        12 2 22 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0685 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0625 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0391_0266 :
    rowColumnCheck integerGrams directData pair0391 266 = true := by
  apply row_decoded_column integerGrams directData pair0391 pair0266
    266 pair_query0266.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair0266
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0391 pair0266
      6 10 4 8 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0391.permutations pair_query0266.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0391 pair0266
        391 266 64 1 12 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0391 pair_query0266
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 8 10
        136 1 11 2 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0406 ordered_query0546
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 4 10
        200 2 25 24 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0410 ordered_query0278
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 4 8 6
        200 2 21 20 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0674 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 8 4 6
        136 1 12 1 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0678 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0481 (by decide +kernel))
  · exact scalar065_11

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0391_0329 :
    rowColumnCheck integerGrams directData pair0391 329 = true := by
  apply row_decoded_column integerGrams directData pair0391 pair0329
    329 pair_query0329.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair0329
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0391 pair0329
      6 10 5 9 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query0391.permutations pair_query0329.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0391 pair0329
        391 329 64 1 12 11 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query0391 pair_query0329
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 9 10
        128 1 21 32 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query0613
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0872 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 5 10
        192 2 26 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0411 ordered_query0345
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 5 9 6
        192 2 22 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0675 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 9 5 6
        128 1 22 31 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0679 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0911 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_0391_0391 :
    rowColumnCheck integerGrams directData pair0391 391 = true := by
  apply row_decoded_column integerGrams directData pair0391 pair0391
    391 pair_query0391.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair0391
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0391 pair0391
      6 10 6 10 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query0391.permutations pair_query0391.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0391 pair0391
        391 391 64 1 12 12 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query0391 pair_query0391
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 10 10
        0 0 6 10 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query0680
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0412 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 6 10
        64 1 32 32 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query0412
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 6 10 6
        64 1 22 22 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query0676 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0902 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 10 6 6
        0 0 10 6 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query0680 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0676 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_0391_0452 :
    rowColumnCheck integerGrams directData pair0391 452 = true := by
  apply row_decoded_column integerGrams directData pair0391 pair0452
    452 pair_query0452.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair0452
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0391 pair0452
      6 10 7 11 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query0391.permutations pair_query0452.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0391 pair0452
        391 452 64 1 12 13 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query0391 pair_query0452
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 11 10
        8 1 21 32 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query0747
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0872 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 7 10
        72 2 26 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0413 ordered_query0479
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 7 11 6
        72 2 22 23 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0677 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 11 7 6
        8 1 22 31 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0681 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0911 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_0391_0958 :
    rowColumnCheck integerGrams directData pair0391 958 = true := by
  apply row_decoded_column integerGrams directData pair0391 pair0958
    958 pair_query0958.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair0958
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0391 pair0958
      6 10 16 22 0
      0 0 0 0
      pair_query0391.permutations pair_query0958.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0391 pair0958
        391 958 64 1 12 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0391 pair_query0958
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 16 22 10
        142 3 2 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0418 ordered_query1484
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 22 16 10
        206 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0424 ordered_query1082
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 16 22 6
        206 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0686 ordered_query1480
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 22 16 6
        142 3 5 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0692 ordered_query1078
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0391_1151 :
    rowColumnCheck integerGrams directData pair0391 1151 = true := by
  apply row_decoded_column integerGrams directData pair0391 pair1151
    1151 pair_query1151.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair1151
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0391 pair1151
      6 10 20 21 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0391.permutations pair_query1151.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0391 pair1151
        391 1151 64 1 12 14 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0391 pair_query1151
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 21 10
        138 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0422 ordered_query1417
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 21 20 10
        202 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0423 ordered_query1350
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 20 21 6
        202 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0690 ordered_query1413
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 21 20 6
        138 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0691 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0391_1294 :
    rowColumnCheck integerGrams directData pair0391 1294 = true := by
  apply row_decoded_column integerGrams directData pair0391 pair1294
    1294 pair_query1294.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair1294
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0391 pair1294
      6 10 23 29 0
      0 0 0 0
      pair_query0391.permutations pair_query1294.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0391 pair1294
        391 1294 64 1 12 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0391 pair_query1294
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 23 29 10
        174 3 2 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0425 ordered_query1953
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 29 23 10
        238 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0431 ordered_query1551
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 23 29 6
        238 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0693 ordered_query1949
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 29 23 6
        174 3 5 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0699 ordered_query1547
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0391_1459 :
    rowColumnCheck integerGrams directData pair0391 1459 = true := by
  apply row_decoded_column integerGrams directData pair0391 pair1459
    1459 pair_query1459.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair1459
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0391 pair1459
      6 10 27 28 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0391.permutations pair_query1459.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0391 pair1459
        391 1459 64 1 12 15 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0391 pair_query1459
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 28 10
        170 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0429 ordered_query1886
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 28 27 10
        234 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0430 ordered_query1819
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 27 28 6
        234 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0697 ordered_query1882
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 28 27 6
        170 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0698 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0391_1581 :
    rowColumnCheck integerGrams directData pair0391 1581 = true := by
  apply row_decoded_column integerGrams directData pair0391 pair1581
    1581 pair_query1581.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair1581
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0391 pair1581
      6 10 30 36 0
      0 0 0 0
      pair_query0391.permutations pair_query1581.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0391 pair1581
        391 1581 64 1 12 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0391 pair_query1581
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 30 36 10
        172 3 2 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0432 ordered_query2422
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 36 30 10
        236 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0438 ordered_query2020
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 30 36 6
        236 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0700 ordered_query2418
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 36 30 6
        172 3 5 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0706 ordered_query2016
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0391_1718 :
    rowColumnCheck integerGrams directData pair0391 1718 = true := by
  apply row_decoded_column integerGrams directData pair0391 pair1718
    1718 pair_query1718.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair1718
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0391 pair1718
      6 10 34 35 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0391.permutations pair_query1718.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0391 pair1718
        391 1718 64 1 12 16 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0391 pair_query1718
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 35 10
        168 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0436 ordered_query2355
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 35 34 10
        232 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0437 ordered_query2288
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 34 35 6
        232 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0704 ordered_query2351
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 35 34 6
        168 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0705 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0391_1819 :
    rowColumnCheck integerGrams directData pair0391 1819 = true := by
  apply row_decoded_column integerGrams directData pair0391 pair1819
    1819 pair_query1819.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair1819
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0391 pair1819
      6 10 37 43 0
      0 0 0 0
      pair_query0391.permutations pair_query1819.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0391 pair1819
        391 1819 64 1 12 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0391 pair_query1819
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 37 43 10
        141 3 2 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0439 ordered_query2891
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 43 37 10
        205 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0445 ordered_query2489
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 37 43 6
        205 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0707 ordered_query2887
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 43 37 6
        141 3 5 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0713 ordered_query2485
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0391_1928 :
    rowColumnCheck integerGrams directData pair0391 1928 = true := by
  apply row_decoded_column integerGrams directData pair0391 pair1928
    1928 pair_query1928.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair1928
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0391 pair1928
      6 10 41 42 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0391.permutations pair_query1928.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0391 pair1928
        391 1928 64 1 12 17 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0391 pair_query1928
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 42 10
        137 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0443 ordered_query2824
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 42 41 10
        201 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0444 ordered_query2757
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 41 42 6
        201 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0711 ordered_query2820
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 42 41 6
        137 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0712 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0391_2074 :
    rowColumnCheck integerGrams directData pair0391 2074 = true := by
  apply row_decoded_column integerGrams directData pair0391 pair2074
    2074 pair_query2074.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair2074
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0391 pair2074
      6 10 47 53 0
      0 0 0 0
      pair_query0391.permutations pair_query2074.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0391 pair2074
        391 2074 64 1 12 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0391 pair_query2074
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 47 53 10
        157 3 2 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0449 ordered_query3561
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 53 47 10
        221 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0455 ordered_query3159
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 47 53 6
        221 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0717 ordered_query3557
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 53 47 6
        157 3 5 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0723 ordered_query3155
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0391_2143 :
    rowColumnCheck integerGrams directData pair0391 2143 = true := by
  apply row_decoded_column integerGrams directData pair0391 pair2143
    2143 pair_query2143.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair2143
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0391 pair2143
      6 10 51 52 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0391.permutations pair_query2143.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0391 pair2143
        391 2143 64 1 12 18 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0391 pair_query2143
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 52 10
        153 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0453 ordered_query3494
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 52 51 10
        217 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0454 ordered_query3427
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 51 52 6
        217 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0721 ordered_query3490
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 52 51 6
        153 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0722 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0391_2229 :
    rowColumnCheck integerGrams directData pair0391 2229 = true := by
  apply row_decoded_column integerGrams directData pair0391 pair2229
    2229 pair_query2229.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair2229
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0391 pair2229
      6 10 57 63 0
      0 0 0 0
      pair_query0391.permutations pair_query2229.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0391 pair2229
        391 2229 64 1 12 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0391 pair_query2229
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 57 63 10
        156 3 2 13 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0459 ordered_query4231
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 63 57 10
        220 3 5 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0465 ordered_query3829
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 57 63 6
        220 3 2 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0727 ordered_query4227
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 63 57 6
        156 3 5 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0733 ordered_query3825
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0097 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0391_2258 :
    rowColumnCheck integerGrams directData pair0391 2258 = true := by
  apply row_decoded_column integerGrams directData pair0391 pair2258
    2258 pair_query2258.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0391 pair2258
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0391 pair2258
      6 10 61 62 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0391.permutations pair_query2258.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0391 pair2258
        391 2258 64 1 12 19 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0391 pair_query2258
        holo_map064 holo_dim1 holo_nums1
        entry_holo1_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 61 62 10
        152 2 2 12 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0463 ordered_query4164
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 62 61 10
        216 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0464 ordered_query4097
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 61 62 6
        216 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0731 ordered_query4160
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 10 62 61 6
        152 2 3 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0732 ordered_query4093
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0095 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0392_0013 :
    rowColumnCheck integerGrams directData pair0392 13 = true := by
  apply row_decoded_column integerGrams directData pair0392 pair0013
    13 pair_query0013.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair0013
    23865452385123749400000000000 0 (-4)
    (43959003320686355992444273920 + (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0392 pair0013
      6 11 0 13 43959003320686355992444273920
      12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520
      pair_query0392.permutations pair_query0013.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0392 pair0013
        392 13 72 2 13 0 14
        (-1) 1 (-43959003320686355992444273920) 43959003320686355992444273920
        _ _ IntegerQuarticData.holo2 pair_query0392 pair_query0013
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0182 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 13 11
        140 2 17 26 28
        1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query0402 ordered_query0882
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 0 11
        196 2 22 0 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query0415 ordered_query0011
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0616 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 0 13 6
        196 2 17 27 28
        1 1 12875701554952160401888931520 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query0737 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 13 0 6
        140 2 23 0 28
        (-1) 1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query0750 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0644 (by decide +kernel))
  · exact scalar056_04

theorem coefficient_0392_0078 :
    rowColumnCheck integerGrams directData pair0392 78 = true := by
  apply row_decoded_column integerGrams directData pair0392 pair0078
    78 pair_query0078.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair0078
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0392 pair0078
      6 11 1 12 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0392.permutations pair_query0078.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0392 pair0078
        392 78 72 2 13 1 14
        (-1) 1 (-48757056057902854962638029692) 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0392 pair_query0078
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0183 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 12 11
        132 2 18 24 28
        (-1) 1 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0403 ordered_query0815
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0528 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 1 11
        204 2 21 8 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0414 ordered_query0078
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0596 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 1 12 6
        204 2 19 24 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0738 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0556 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 12 1 6
        132 2 21 9 28
        1 (-1) 36054716399599463140659507423 (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0749 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0597 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0392_0146 :
    rowColumnCheck integerGrams directData pair0392 146 = true := by
  apply row_decoded_column integerGrams directData pair0392 pair0146
    146 pair_query0146.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair0146
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0392 pair0146
      6 11 2 15 0
      0 0 0 0
      pair_query0392.permutations pair_query0146.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0392 pair0146
        392 146 72 2 13 8 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0392 pair_query0146
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 15 11
        4 1 12 33 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query1016
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0513 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 2 11
        76 2 22 8 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0417 ordered_query0145
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0624 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 2 15 6
        76 2 19 27 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0739 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0559 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 15 2 6
        4 1 23 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0752 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0922 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0392_0209 :
    rowColumnCheck integerGrams directData pair0392 209 = true := by
  apply row_decoded_column integerGrams directData pair0392 pair0209
    209 pair_query0209.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair0209
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0392 pair0209
      6 11 3 14 0
      0 0 0 0
      pair_query0392.permutations pair_query0209.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0392 pair0209
        392 209 72 2 13 9 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0392 pair_query0209
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0191 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 14 11
        12 2 18 26 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0405 ordered_query0949
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0530 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 3 11
        68 1 22 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query0212
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0883 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 3 14 6
        68 1 13 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0740 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 14 3 6
        12 2 23 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0751 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0653 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0392_0267 :
    rowColumnCheck integerGrams directData pair0392 267 = true := by
  apply row_decoded_column integerGrams directData pair0392 pair0267
    267 pair_query0267.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair0267
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0392 pair0267
      6 11 4 9 0
      0 0 0 0
      pair_query0392.permutations pair_query0267.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0392 pair0267
        392 267 72 2 13 11 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0392 pair_query0267
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 9 11
        136 1 11 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query0614
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0462 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 4 11
        192 2 26 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0411 ordered_query0279
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 4 9 6
        192 2 21 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0741 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 9 4 6
        136 1 32 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0746 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1281 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0392_0328 :
    rowColumnCheck integerGrams directData pair0392 328 = true := by
  apply row_decoded_column integerGrams directData pair0392 pair0328
    328 pair_query0328.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair0328
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0392 pair0328
      6 11 5 8 0
      0 0 0 0
      pair_query0392.permutations pair_query0328.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0392 pair0328
        392 328 72 2 13 10 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0392 pair_query0328
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 8 11
        128 1 21 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query0547
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0842 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 5 11
        200 2 25 26 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0410 ordered_query0346
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0726 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 5 8 6
        200 2 23 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0742 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0664 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 8 5 6
        128 1 12 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0745 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0511 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0392_0392 :
    rowColumnCheck integerGrams directData pair0392 392 = true := by
  apply row_decoded_column integerGrams directData pair0392 pair0392
    392 pair_query0392.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair0392
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0392 pair0392
      6 11 6 11 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query0392.permutations pair_query0392.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0392 pair0392
        392 392 72 2 13 13 14
        (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query0392 pair_query0392
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0195 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 11 11
        0 0 6 11 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query0748
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0413 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 6 11
        72 2 26 26 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query0413 ordered_query0413
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0754 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 6 11 6
        72 2 23 23 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query0743 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0667 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 11 6 6
        0 0 11 6 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query0748 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0743 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_0392_0451 :
    rowColumnCheck integerGrams directData pair0392 451 = true := by
  apply row_decoded_column integerGrams directData pair0392 pair0451
    451 pair_query0451.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair0451
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0392 pair0451
      6 11 7 10 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query0392.permutations pair_query0451.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0392 pair0451
        392 451 72 2 13 12 14
        (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query0392 pair_query0451
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0194 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 10 11
        8 1 21 22 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0409 ordered_query0681
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0862 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 7 11
        64 1 32 33 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0412 ordered_query0480
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 7 10 6
        64 1 23 22 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0744 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0942 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 10 7 6
        8 1 32 31 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0747 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1311 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_0392_1008 :
    rowColumnCheck integerGrams directData pair0392 1008 = true := by
  apply row_decoded_column integerGrams directData pair0392 pair1008
    1008 pair_query1008.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair1008
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0392 pair1008
      6 11 17 22 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0392.permutations pair_query1008.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0392 pair1008
        392 1008 72 2 13 2 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0392 pair_query1008
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0184 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 17 22 11
        134 3 3 13 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0419 ordered_query1485
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 22 17 11
        206 3 5 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0424 ordered_query1150
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 17 22 6
        206 3 4 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0754 ordered_query1480
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 22 17 6
        134 3 5 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0759 ordered_query1145
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0392_1337 :
    rowColumnCheck integerGrams directData pair0392 1337 = true := by
  apply row_decoded_column integerGrams directData pair0392 pair1337
    1337 pair_query1337.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair1337
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0392 pair1337
      6 11 24 29 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0392.permutations pair_query1337.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0392 pair1337
        392 1337 72 2 13 3 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0392 pair_query1337
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0185 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 24 29 11
        166 3 3 13 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0426 ordered_query1954
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 29 24 11
        238 3 5 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0431 ordered_query1619
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 24 29 6
        238 3 4 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0761 ordered_query1949
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 29 24 6
        166 3 5 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0766 ordered_query1614
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0392_1617 :
    rowColumnCheck integerGrams directData pair0392 1617 = true := by
  apply row_decoded_column integerGrams directData pair0392 pair1617
    1617 pair_query1617.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair1617
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0392 pair1617
      6 11 31 36 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0392.permutations pair_query1617.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0392 pair1617
        392 1617 72 2 13 4 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0392 pair_query1617
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0186 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 31 36 11
        164 3 3 13 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0433 ordered_query2423
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 36 31 11
        236 3 5 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0438 ordered_query2088
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 31 36 6
        236 3 4 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0768 ordered_query2418
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 36 31 6
        164 3 5 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0773 ordered_query2083
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0392_1848 :
    rowColumnCheck integerGrams directData pair0392 1848 = true := by
  apply row_decoded_column integerGrams directData pair0392 pair1848
    1848 pair_query1848.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair1848
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0392 pair1848
      6 11 38 43 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0392.permutations pair_query1848.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0392 pair1848
        392 1848 72 2 13 5 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0392 pair_query1848
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 38 43 11
        133 3 3 13 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0440 ordered_query2892
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 43 38 11
        205 3 5 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0445 ordered_query2557
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 38 43 6
        205 3 4 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0775 ordered_query2887
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 43 38 6
        133 3 5 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0780 ordered_query2552
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0392_2093 :
    rowColumnCheck integerGrams directData pair0392 2093 = true := by
  apply row_decoded_column integerGrams directData pair0392 pair2093
    2093 pair_query2093.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair2093
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0392 pair2093
      6 11 48 53 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0392.permutations pair_query2093.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0392 pair2093
        392 2093 72 2 13 6 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0392 pair_query2093
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0188 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 48 53 11
        149 3 3 13 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0450 ordered_query3562
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 53 48 11
        221 3 5 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0455 ordered_query3227
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 48 53 6
        221 3 4 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0785 ordered_query3557
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 53 48 6
        149 3 5 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0790 ordered_query3222
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0392_2238 :
    rowColumnCheck integerGrams directData pair0392 2238 = true := by
  apply row_decoded_column integerGrams directData pair0392 pair2238
    2238 pair_query2238.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0392 pair2238
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0392 pair2238
      6 11 58 63 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0392.permutations pair_query2238.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0392 pair2238
        392 2238 72 2 13 7 14
        (-1) 1 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0392 pair_query2238
        holo_map072 holo_dim2 holo_nums2
        entry_holo2_0189 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 58 63 11
        148 3 3 13 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0460 ordered_query4232
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0067 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 63 58 11
        220 3 5 9 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0465 ordered_query3897
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 58 63 6
        220 3 4 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0795 ordered_query4227
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 11 63 58 6
        148 3 5 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0800 ordered_query3892
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0100 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0393_0010 :
    rowColumnCheck integerGrams directData pair0393 10 = true := by
  apply row_decoded_column integerGrams directData pair0393 pair0010
    10 pair_query0010.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair0010
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0393 pair0010
      6 12 0 10 0
      0 0 0 0
      pair_query0393.permutations pair_query0010.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0393 pair0010
        393 10 204 2 11 0 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0393 pair_query0010
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 10 12
        140 2 17 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0402 ordered_query0682
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 0 12
        64 1 32 0 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query0012
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 0 10 6
        64 1 10 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0804 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0422 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 10 0 6
        140 2 24 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0814 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0672 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0393_0077 :
    rowColumnCheck integerGrams directData pair0393 77 = true := by
  apply row_decoded_column integerGrams directData pair0393 pair0077
    77 pair_query0077.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair0077
    23865452385123749400000000000 0 (-4)
    (181455657647865285794310501300 + ((-34242231940427512342629963675) + ((-8754044484232528676503037730) + ((-8754044484232528676503037730) + (-34243527198477718498674462165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0393 pair0077
      6 12 1 11 181455657647865285794310501300
      (-34242231940427512342629963675) (-8754044484232528676503037730) (-8754044484232528676503037730) (-34243527198477718498674462165)
      pair_query0393.permutations pair_query0077.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0393 pair0077
        393 77 204 2 11 8 14
        (-1) (-1) 181455657647865285794310501300 181455657647865285794310501300
        _ _ IntegerQuarticData.holo2 pair_query0393 pair_query0077
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0162 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 11 12
        132 2 18 21 28
        (-1) 1 34242231940427512342629963675 (-34242231940427512342629963675) IntegerQuarticData.mixed2
        ordered_query0403 ordered_query0749
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 1 12
        72 2 26 1 28
        (-1) 1 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0413 ordered_query0079
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 1 11 6
        72 2 10 23 28
        1 (-1) 8754044484232528676503037730 (-8754044484232528676503037730) IntegerQuarticData.mixed2
        ordered_query0805 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 11 1 6
        132 2 24 9 28
        1 (-1) 34243527198477718498674462165 (-34243527198477718498674462165) IntegerQuarticData.mixed2
        ordered_query0815 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
  · exact scalar056_03

theorem coefficient_0393_0139 :
    rowColumnCheck integerGrams directData pair0393 139 = true := by
  apply row_decoded_column integerGrams directData pair0393 pair0139
    139 pair_query0139.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair0139
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0393 pair0139
      6 12 2 8 0
      0 0 0 0
      pair_query0393.permutations pair_query0139.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0393 pair0139
        393 139 204 2 11 1 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0393 pair_query0139
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0155 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 8 12
        4 1 12 20 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query0548
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0500 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 2 12
        200 2 25 1 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0410 ordered_query0146
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0701 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 2 8 6
        200 2 10 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0806 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 8 2 6
        4 1 30 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0812 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1202 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0393_0204 :
    rowColumnCheck integerGrams directData pair0393 204 = true := by
  apply row_decoded_column integerGrams directData pair0393 pair0204
    204 pair_query0204.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair0204
    23865452385123749400000000000 0 4
    ((-181455657647865285794310501300) + (34242231940427512342629963675 + (8754044484232528676503037730 + (8754044484232528676503037730 + 34243527198477718498674462165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0393 pair0204
      6 12 3 9 (-181455657647865285794310501300)
      34242231940427512342629963675 8754044484232528676503037730 8754044484232528676503037730 34243527198477718498674462165
      pair_query0393.permutations pair_query0204.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0393 pair0204
        393 204 204 2 11 9 14
        (-1) (-1) (-181455657647865285794310501300) (-181455657647865285794310501300)
        _ _ IntegerQuarticData.holo2 pair_query0393 pair_query0204
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0163 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 9 12
        12 2 18 21 28
        1 1 34242231940427512342629963675 34242231940427512342629963675 IntegerQuarticData.mixed2
        ordered_query0405 ordered_query0615
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0525 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 3 12
        192 2 26 1 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0411 ordered_query0213
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0729 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 3 9 6
        192 2 10 23 28
        1 1 8754044484232528676503037730 8754044484232528676503037730 IntegerQuarticData.mixed2
        ordered_query0807 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0303 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 9 3 6
        12 2 24 9 28
        1 1 34243527198477718498674462165 34243527198477718498674462165 IntegerQuarticData.mixed2
        ordered_query0813 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0681 (by decide +kernel))
  · exact scalar056_08

theorem coefficient_0393_0272 :
    rowColumnCheck integerGrams directData pair0393 272 = true := by
  apply row_decoded_column integerGrams directData pair0393 pair0272
    272 pair_query0272.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair0272
    23865452385123749400000000000 0 4
    ((-184442809528552495319483134050) + (56544334180757666293273558335 + ((-12648297200492626168200029325) + ((-12648297200492626168200029325) + 57733260208285083762609634365))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0393 pair0272
      6 12 4 14 (-184442809528552495319483134050)
      56544334180757666293273558335 (-12648297200492626168200029325) (-12648297200492626168200029325) 57733260208285083762609634365
      pair_query0393.permutations pair_query0272.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0393 pair0272
        393 272 204 2 11 10 14
        (-1) (-1) (-184442809528552495319483134050) (-184442809528552495319483134050)
        _ _ IntegerQuarticData.holo2 pair_query0393 pair_query0272
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0164 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 14 12
        136 1 11 13 40
        1 1 56544334180757666293273558335 56544334180757666293273558335 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query0950
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0453 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 4 12
        68 1 22 20 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0416 ordered_query0280
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0900 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 4 14 6
        68 1 30 32 40
        (-1) (-1) (-12648297200492626168200029325) (-12648297200492626168200029325) IntegerQuarticData.mixed1
        ordered_query0808 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1232 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 14 4 6
        136 1 3 1 40
        1 1 57733260208285083762609634365 57733260208285083762609634365 IntegerQuarticData.mixed1
        ordered_query0818 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0121 (by decide +kernel))
  · exact scalar056_09

theorem coefficient_0393_0335 :
    rowColumnCheck integerGrams directData pair0393 335 = true := by
  apply row_decoded_column integerGrams directData pair0393 pair0335
    335 pair_query0335.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair0335
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0393 pair0335
      6 12 5 15 0
      0 0 0 0
      pair_query0393.permutations pair_query0335.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0393 pair0335
        393 335 204 2 11 12 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0393 pair_query0335
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0166 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 15 12
        128 1 21 13 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query1017
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0853 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 5 12
        76 2 22 21 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0417 ordered_query0347
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 5 15 6
        76 2 24 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0809 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 15 5 6
        128 1 3 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0819 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0151 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0393_0393 :
    rowColumnCheck integerGrams directData pair0393 393 = true := by
  apply row_decoded_column integerGrams directData pair0393 pair0393
    393 pair_query0393.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair0393
    23865452385123749400000000000 16 4
    (189990869593946265238772052675 + ((-15543278036608574194811848980) + (63741653052967504025033587965 + (63739462047788371925818057320 + (-15543278036608574194811848980)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0393 pair0393
      6 12 6 12 189990869593946265238772052675
      (-15543278036608574194811848980) 63741653052967504025033587965 63739462047788371925818057320 (-15543278036608574194811848980)
      pair_query0393.permutations pair_query0393.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0393 pair0393
        393 393 204 2 11 11 14
        (-1) (-1) 189990869593946265238772052675 189990869593946265238772052675
        _ _ IntegerQuarticData.holo2 pair_query0393 pair_query0393
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0165 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 12 12
        0 0 6 12 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0408 ordered_query0816
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0414 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 6 12
        204 2 21 21 28
        (-1) (-1) 63741653052967504025033587965 63741653052967504025033587965 IntegerQuarticData.mixed2
        ordered_query0414 ordered_query0414
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0609 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 6 12 6
        204 2 24 24 28
        (-1) (-1) 63739462047788371925818057320 63739462047788371925818057320 IntegerQuarticData.mixed2
        ordered_query0810 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0696 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 12 6 6
        0 0 12 6 67
        1 1 (-15543278036608574194811848980) (-15543278036608574194811848980) IntegerQuarticData.mixed0
        ordered_query0816 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0810 (by decide +kernel))
  · exact scalar056_14

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0393_0454 :
    rowColumnCheck integerGrams directData pair0393 454 = true := by
  apply row_decoded_column integerGrams directData pair0393 pair0454
    454 pair_query0454.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair0454
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0393 pair0454
      6 12 7 13 0
      0 0 0 0
      pair_query0393.permutations pair_query0454.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0393 pair0454
        393 454 204 2 11 13 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0393 pair_query0454
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0167 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 13 12
        8 1 21 13 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query0883
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0853 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 7 12
        196 2 22 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0415 ordered_query0481
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0637 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 7 13 6
        196 2 24 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0811 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0699 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 13 7 6
        8 1 3 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0817 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0151 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0393_1056 :
    rowColumnCheck integerGrams directData pair0393 1056 = true := by
  apply row_decoded_column integerGrams directData pair0393 pair1056
    1056 pair_query1056.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair1056
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0393 pair1056
      6 12 18 21 0
      0 0 0 0
      pair_query0393.permutations pair_query1056.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0393 pair1056
        393 1056 204 2 11 2 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0393 pair_query1056
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 21 12
        6 2 3 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0420 ordered_query1419
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 21 18 12
        202 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0423 ordered_query1218
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 18 21 6
        202 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0822 ordered_query1413
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 21 18 6
        6 2 9 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0825 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0393_1378 :
    rowColumnCheck integerGrams directData pair0393 1378 = true := by
  apply row_decoded_column integerGrams directData pair0393 pair1378
    1378 pair_query1378.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair1378
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0393 pair1378
      6 12 25 28 0
      0 0 0 0
      pair_query0393.permutations pair_query1378.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0393 pair1378
        393 1378 204 2 11 3 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0393 pair_query1378
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 28 12
        38 2 3 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0427 ordered_query1888
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 28 25 12
        234 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0430 ordered_query1687
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 25 28 6
        234 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0829 ordered_query1882
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 28 25 6
        38 2 9 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0832 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0393_1651 :
    rowColumnCheck integerGrams directData pair0393 1651 = true := by
  apply row_decoded_column integerGrams directData pair0393 pair1651
    1651 pair_query1651.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair1651
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0393 pair1651
      6 12 32 35 0
      0 0 0 0
      pair_query0393.permutations pair_query1651.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0393 pair1651
        393 1651 204 2 11 4 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0393 pair_query1651
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0158 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 35 12
        36 2 3 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0434 ordered_query2357
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 35 32 12
        232 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0437 ordered_query2156
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 32 35 6
        232 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0836 ordered_query2351
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 35 32 6
        36 2 9 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0839 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0393_1875 :
    rowColumnCheck integerGrams directData pair0393 1875 = true := by
  apply row_decoded_column integerGrams directData pair0393 pair1875
    1875 pair_query1875.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair1875
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0393 pair1875
      6 12 39 42 0
      0 0 0 0
      pair_query0393.permutations pair_query1875.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0393 pair1875
        393 1875 204 2 11 5 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0393 pair_query1875
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0159 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 42 12
        5 2 3 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0441 ordered_query2826
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 42 39 12
        201 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0444 ordered_query2625
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 39 42 6
        201 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0843 ordered_query2820
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 42 39 6
        5 2 9 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0846 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0393_2110 :
    rowColumnCheck integerGrams directData pair0393 2110 = true := by
  apply row_decoded_column integerGrams directData pair0393 pair2110
    2110 pair_query2110.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair2110
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0393 pair2110
      6 12 49 52 0
      0 0 0 0
      pair_query0393.permutations pair_query2110.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0393 pair2110
        393 2110 204 2 11 6 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0393 pair_query2110
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0160 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 52 12
        21 2 3 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0451 ordered_query3496
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 52 49 12
        217 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0454 ordered_query3295
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 49 52 6
        217 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0853 ordered_query3490
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 52 49 6
        21 2 9 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0856 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0393_2245 :
    rowColumnCheck integerGrams directData pair0393 2245 = true := by
  apply row_decoded_column integerGrams directData pair0393 pair2245
    2245 pair_query2245.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0393 pair2245
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0393 pair2245
      6 12 59 62 0
      0 0 0 0
      pair_query0393.permutations pair_query2245.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0393 pair2245
        393 2245 204 2 11 7 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0393 pair_query2245
        holo_map204 holo_dim2 holo_nums2
        entry_holo2_0161 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 62 12
        20 2 3 18 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0461 ordered_query4166
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 62 59 12
        216 3 6 8 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0464 ordered_query3965
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0116 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 59 62 6
        216 3 1 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0863 ordered_query4160
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 12 62 59 6
        20 2 9 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0866 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0264 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0394_0011 :
    rowColumnCheck integerGrams directData pair0394 11 = true := by
  apply row_decoded_column integerGrams directData pair0394 pair0011
    11 pair_query0011.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair0011
    23865452385123749400000000000 0 (-4)
    (43959003320686355992444273920 + (12875701554952160401888931520 + (12875701554952160401888931520 + (12875701554952160401888931520 + 12875701554952160401888931520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0394 pair0011
      6 13 0 11 43959003320686355992444273920
      12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520 12875701554952160401888931520
      pair_query0394.permutations pair_query0011.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0394 pair0011
        394 11 196 2 12 0 14
        1 1 43959003320686355992444273920 43959003320686355992444273920
        _ _ IntegerQuarticData.holo2 pair_query0394 pair_query0011
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 11 13
        140 2 17 23 28
        1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query0402 ordered_query0750
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 0 13
        72 2 26 0 28
        (-1) 1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query0413 ordered_query0013
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0728 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 0 11 6
        72 2 17 23 28
        1 (-1) (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query0871 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 11 0 6
        140 2 26 0 28
        (-1) 1 (-12875701554952160401888931520) 12875701554952160401888931520 IntegerQuarticData.mixed2
        ordered_query0882 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0728 (by decide +kernel))
  · exact scalar056_04

theorem coefficient_0394_0076 :
    rowColumnCheck integerGrams directData pair0394 76 = true := by
  apply row_decoded_column integerGrams directData pair0394 pair0076
    76 pair_query0076.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair0076
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0394 pair0076
      6 13 1 10 0
      0 0 0 0
      pair_query0394.permutations pair_query0076.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0394 pair0076
        394 76 196 2 12 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0394 pair_query0076
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 10 13
        132 2 18 22 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0403 ordered_query0683
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 1 13
        64 1 32 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query0080
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1281 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 1 10 6
        64 1 11 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0872 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0462 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 10 1 6
        132 2 27 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0881 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0765 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0394_0140 :
    rowColumnCheck integerGrams directData pair0394 140 = true := by
  apply row_decoded_column integerGrams directData pair0394 pair0140
    140 pair_query0140.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair0140
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0394 pair0140
      6 13 2 9 0
      0 0 0 0
      pair_query0394.permutations pair_query0140.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0394 pair0140
        394 140 196 2 12 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0394 pair_query0140
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 9 13
        4 1 12 21 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query0616
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0501 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 2 13
        192 2 26 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0411 ordered_query0147
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0736 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 2 9 6
        192 2 19 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0873 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 9 2 6
        4 1 31 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0880 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1242 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0394_0203 :
    rowColumnCheck integerGrams directData pair0394 203 = true := by
  apply row_decoded_column integerGrams directData pair0394 pair0203
    203 pair_query0203.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair0203
    23865452385123749400000000000 0 4
    (48757056057902854962638029692 + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + ((-36054716399599463140659507423) + (-36054716399599463140659507423)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0394 pair0203
      6 13 3 8 48757056057902854962638029692
      (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423) (-36054716399599463140659507423)
      pair_query0394.permutations pair_query0203.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0394 pair0203
        394 203 196 2 12 1 14
        1 1 48757056057902854962638029692 48757056057902854962638029692
        _ _ IntegerQuarticData.holo2 pair_query0394 pair_query0203
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 8 13
        12 2 18 20 28
        1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0405 ordered_query0549
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 3 13
        200 2 25 9 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0410 ordered_query0214
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 3 8 6
        200 2 18 20 28
        (-1) (-1) (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0874 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 8 3 6
        12 2 25 9 28
        1 1 (-36054716399599463140659507423) (-36054716399599463140659507423) IntegerQuarticData.mixed2
        ordered_query0879 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
  · exact scalar056_12

theorem coefficient_0394_0273 :
    rowColumnCheck integerGrams directData pair0394 273 = true := by
  apply row_decoded_column integerGrams directData pair0394 pair0273
    273 pair_query0273.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair0273
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0394 pair0273
      6 13 4 15 0
      0 0 0 0
      pair_query0394.permutations pair_query0273.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0394 pair0273
        394 273 196 2 12 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0394 pair_query0273
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 15 13
        136 1 11 33 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query1018
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0473 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 4 13
        76 2 22 20 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0417 ordered_query0281
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 4 15 6
        76 2 25 27 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0875 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 15 4 6
        136 1 23 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0886 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0921 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0394_0334 :
    rowColumnCheck integerGrams directData pair0394 334 = true := by
  apply row_decoded_column integerGrams directData pair0394 pair0334
    334 pair_query0334.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair0334
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0394 pair0334
      6 13 5 14 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query0394.permutations pair_query0334.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0394 pair0334
        394 334 196 2 12 13 14
        1 1 (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query0394 pair_query0334
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 14 13
        128 1 21 23 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0407 ordered_query0951
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0863 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 5 13
        68 1 22 21 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0416 ordered_query0348
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0901 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 5 14 6
        68 1 31 32 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0876 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1272 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 14 5 6
        128 1 33 31 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0885 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1351 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_0394_0394 :
    rowColumnCheck integerGrams directData pair0394 394 = true := by
  apply row_decoded_column integerGrams directData pair0394 pair0394
    394 pair_query0394.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair0394
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0394 pair0394
      6 13 6 13 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query0394.permutations pair_query0394.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0394 pair0394
        394 394 196 2 12 12 14
        1 1 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query0394 pair_query0394
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 13 13
        0 0 6 13 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query0884
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0415 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 6 13
        196 2 22 22 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query0415 ordered_query0415
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 6 13 6
        196 2 27 27 28
        1 1 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query0877 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 13 6 6
        0 0 13 6 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query0884 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0877 (by decide +kernel))
  · exact scalar056_15

theorem coefficient_0394_0453 :
    rowColumnCheck integerGrams directData pair0394 453 = true := by
  apply row_decoded_column integerGrams directData pair0394 pair0453
    453 pair_query0453.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair0453
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0394 pair0453
      6 13 7 12 0
      0 0 0 0
      pair_query0394.permutations pair_query0453.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0394 pair0453
        394 453 196 2 12 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0394 pair_query0453
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 12 13
        8 1 21 3 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query0817
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0843 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 7 13
        204 2 21 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0414 ordered_query0482
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0611 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 7 12 6
        204 2 26 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0878 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0752 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 12 7 6
        8 1 13 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0883 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0551 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0394_1104 :
    rowColumnCheck integerGrams directData pair0394 1104 = true := by
  apply row_decoded_column integerGrams directData pair0394 pair1104
    1104 pair_query1104.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair1104
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0394 pair1104
      6 13 19 21 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0394.permutations pair_query1104.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0394 pair1104
        394 1104 196 2 12 2 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0394 pair_query1104
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 19 21 13
        14 3 3 12 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0421 ordered_query1420
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 21 19 13
        202 3 6 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0423 ordered_query1286
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 19 21 6
        202 3 3 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0890 ordered_query1413
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 21 19 6
        14 3 6 10 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0892 ordered_query1279
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0394_1419 :
    rowColumnCheck integerGrams directData pair0394 1419 = true := by
  apply row_decoded_column integerGrams directData pair0394 pair1419
    1419 pair_query1419.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair1419
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0394 pair1419
      6 13 26 28 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0394.permutations pair_query1419.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0394 pair1419
        394 1419 196 2 12 3 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0394 pair_query1419
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 26 28 13
        46 3 3 12 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0428 ordered_query1889
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 28 26 13
        234 3 6 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0430 ordered_query1755
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 26 28 6
        234 3 3 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0897 ordered_query1882
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 28 26 6
        46 3 6 10 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0899 ordered_query1748
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0394_1685 :
    rowColumnCheck integerGrams directData pair0394 1685 = true := by
  apply row_decoded_column integerGrams directData pair0394 pair1685
    1685 pair_query1685.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair1685
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0394 pair1685
      6 13 33 35 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0394.permutations pair_query1685.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0394 pair1685
        394 1685 196 2 12 4 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0394 pair_query1685
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 33 35 13
        44 3 3 12 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0435 ordered_query2358
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 35 33 13
        232 3 6 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0437 ordered_query2224
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 33 35 6
        232 3 3 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0904 ordered_query2351
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 35 33 6
        44 3 6 10 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0906 ordered_query2217
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0394_1902 :
    rowColumnCheck integerGrams directData pair0394 1902 = true := by
  apply row_decoded_column integerGrams directData pair0394 pair1902
    1902 pair_query1902.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair1902
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0394 pair1902
      6 13 40 42 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0394.permutations pair_query1902.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0394 pair1902
        394 1902 196 2 12 5 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0394 pair_query1902
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 40 42 13
        13 3 3 12 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0442 ordered_query2827
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 42 40 13
        201 3 6 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0444 ordered_query2693
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 40 42 6
        201 3 3 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0911 ordered_query2820
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 42 40 6
        13 3 6 10 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0913 ordered_query2686
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0394_2127 :
    rowColumnCheck integerGrams directData pair0394 2127 = true := by
  apply row_decoded_column integerGrams directData pair0394 pair2127
    2127 pair_query2127.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair2127
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0394 pair2127
      6 13 50 52 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0394.permutations pair_query2127.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0394 pair2127
        394 2127 196 2 12 6 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0394 pair_query2127
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 50 52 13
        29 3 3 12 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0452 ordered_query3497
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 52 50 13
        217 3 6 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0454 ordered_query3363
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 50 52 6
        217 3 3 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0921 ordered_query3490
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 52 50 6
        29 3 6 10 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0923 ordered_query3356
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0394_2252 :
    rowColumnCheck integerGrams directData pair0394 2252 = true := by
  apply row_decoded_column integerGrams directData pair0394 pair2252
    2252 pair_query2252.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0394 pair2252
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0394 pair2252
      6 13 60 62 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0394.permutations pair_query2252.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0394 pair2252
        394 2252 196 2 12 7 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0394 pair_query2252
        holo_map196 holo_dim2 holo_nums2
        entry_holo2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 60 62 13
        28 3 3 12 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0462 ordered_query4167
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 62 60 13
        216 3 6 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0464 ordered_query4033
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 60 62 6
        216 3 3 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0931 ordered_query4160
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 13 62 60 6
        28 3 6 10 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0933 ordered_query4026
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0395_0008 :
    rowColumnCheck integerGrams directData pair0395 8 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair0008
    8 pair_query0008.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0008
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair0008
      6 14 0 8 0
      0 0 0 0
      pair_query0395.permutations pair_query0008.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair0008
        395 8 68 1 12 0 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query0008
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0240 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 8 14
        140 2 17 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0402 ordered_query0550
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 0 14
        200 2 25 0 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0410 ordered_query0014
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0700 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 0 8 6
        200 2 17 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0938 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 8 0 6
        140 2 25 0 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0946 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0700 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0395_0075 :
    rowColumnCheck integerGrams directData pair0395 75 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair0075
    75 pair_query0075.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0075
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair0075
      6 14 1 9 0
      0 0 0 0
      pair_query0395.permutations pair_query0075.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair0075
        395 75 68 1 12 1 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query0075
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 9 14
        132 2 18 23 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0403 ordered_query0617
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 1 14
        192 2 26 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0411 ordered_query0081
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 1 9 6
        192 2 18 23 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0939 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 9 1 6
        132 2 26 9 28
        (-1) (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0947 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0395_0141 :
    rowColumnCheck integerGrams directData pair0395 141 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair0141
    141 pair_query0141.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0141
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair0141
      6 14 2 10 0
      0 0 0 0
      pair_query0395.permutations pair_query0141.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair0141
        395 141 68 1 12 2 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query0141
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0242 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 10 14
        4 1 12 22 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query0684
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 2 14
        64 1 32 2 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query0148
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 2 10 6
        64 1 12 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0940 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0502 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 10 2 6
        4 1 32 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0948 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1282 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0395_0206 :
    rowColumnCheck integerGrams directData pair0395 206 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair0206
    206 pair_query0206.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0206
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair0206
      6 14 3 11 0
      0 0 0 0
      pair_query0395.permutations pair_query0206.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair0206
        395 206 68 1 12 3 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query0206
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0243 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 11 14
        12 2 18 23 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0405 ordered_query0751
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 3 14
        72 2 26 9 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0413 ordered_query0215
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 3 11 6
        72 2 18 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0941 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0527 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 11 3 6
        12 2 26 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0949 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0737 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0395_0270 :
    rowColumnCheck integerGrams directData pair0395 270 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair0270
    270 pair_query0270.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0270
    23865452385123749400000000000 0 4
    ((-9684843301992766831156323090) + ((-4745051516127706068852747180) + ((-38143431603123409315569091275) + ((-38143431603123409315569091275) + (-4745051516127706068852747180)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair0270
      6 14 4 12 (-9684843301992766831156323090)
      (-4745051516127706068852747180) (-38143431603123409315569091275) (-38143431603123409315569091275) (-4745051516127706068852747180)
      pair_query0395.permutations pair_query0270.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair0270
        395 270 68 1 12 10 20
        (-1) (-1) (-9684843301992766831156323090) (-9684843301992766831156323090)
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query0270
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0250 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 12 14
        136 1 11 3 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0406 ordered_query0818
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 4 14
        204 2 21 20 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0414 ordered_query0282
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0608 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 4 12 6
        204 2 25 24 28
        (-1) (-1) (-38143431603123409315569091275) (-38143431603123409315569091275) IntegerQuarticData.mixed2
        ordered_query0942 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0724 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 12 4 6
        136 1 13 1 40
        1 1 (-4745051516127706068852747180) (-4745051516127706068852747180) IntegerQuarticData.mixed1
        ordered_query0950 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0521 (by decide +kernel))
  · exact scalar065_11

theorem coefficient_0395_0333 :
    rowColumnCheck integerGrams directData pair0395 333 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair0333
    333 pair_query0333.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0333
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair0333
      6 14 5 13 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query0395.permutations pair_query0333.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair0333
        395 333 68 1 12 11 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query0333
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0251 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 13 14
        128 1 21 33 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query0885
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0873 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 5 14
        196 2 22 23 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0415 ordered_query0349
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 5 13 6
        196 2 26 27 28
        1 1 (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0943 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 13 5 6
        128 1 23 31 40
        (-1) (-1) 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0951 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0951 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_0395_0395 :
    rowColumnCheck integerGrams directData pair0395 395 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair0395
    395 pair_query0395.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0395
    23865452385123749400000000000 16 4
    (81352034486840457608465657460 + (21570821950889853441101492190 + (80945875116432414154665679080 + (80945875116432414154665679080 + 21570821950889853441101492190))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair0395
      6 14 6 14 81352034486840457608465657460
      21570821950889853441101492190 80945875116432414154665679080 80945875116432414154665679080 21570821950889853441101492190
      pair_query0395.permutations pair_query0395.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair0395
        395 395 68 1 12 12 20
        (-1) (-1) 81352034486840457608465657460 81352034486840457608465657460
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query0395
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0252 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 14 14
        0 0 6 14 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query0952
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0416 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 6 14
        68 1 22 22 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query0416
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0902 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 6 14 6
        68 1 32 32 40
        (-1) (-1) 80945875116432414154665679080 80945875116432414154665679080 IntegerQuarticData.mixed1
        ordered_query0944 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1312 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 14 6 6
        0 0 14 6 67
        1 1 21570821950889853441101492190 21570821950889853441101492190 IntegerQuarticData.mixed0
        ordered_query0952 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0944 (by decide +kernel))
  · exact scalar065_14

theorem coefficient_0395_0456 :
    rowColumnCheck integerGrams directData pair0395 456 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair0456
    456 pair_query0456.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0456
    23865452385123749400000000000 0 (-4)
    (75804034982608113227010054090 + (22449492619752578117457614895 + ((-12620605340809135930962641940) + ((-12620605340809135930962641940) + 22449492619752578117457614895))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair0456
      6 14 7 15 75804034982608113227010054090
      22449492619752578117457614895 (-12620605340809135930962641940) (-12620605340809135930962641940) 22449492619752578117457614895
      pair_query0395.permutations pair_query0456.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair0456
        395 456 68 1 12 13 20
        (-1) (-1) 75804034982608113227010054090 75804034982608113227010054090
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query0456
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0253 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 15 14
        8 1 21 33 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query1019
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0873 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 7 14
        76 2 22 23 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0417 ordered_query0483
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0639 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 7 15 6
        76 2 26 27 28
        (-1) (-1) (-12620605340809135930962641940) (-12620605340809135930962641940) IntegerQuarticData.mixed2
        ordered_query0945 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0755 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 15 7 6
        8 1 23 31 40
        1 1 22449492619752578117457614895 22449492619752578117457614895 IntegerQuarticData.mixed1
        ordered_query0953 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0951 (by decide +kernel))
  · exact scalar065_13

theorem coefficient_0395_0957 :
    rowColumnCheck integerGrams directData pair0395 957 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair0957
    957 pair_query0957.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair0957
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair0957
      6 14 16 21 0
      0 0 0 0
      pair_query0395.permutations pair_query0957.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair0957
        395 957 68 1 12 4 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query0957
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 16 21 14
        142 3 2 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0418 ordered_query1421
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 21 16 14
        202 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0423 ordered_query1086
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 16 21 6
        202 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0954 ordered_query1413
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 21 16 6
        142 3 6 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0959 ordered_query1078
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0395_1152 :
    rowColumnCheck integerGrams directData pair0395 1152 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair1152
    1152 pair_query1152.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair1152
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair1152
      6 14 20 22 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0395.permutations pair_query1152.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair1152
        395 1152 68 1 12 14 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query1152
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0254 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 22 14
        138 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0422 ordered_query1488
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 22 20 14
        206 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0424 ordered_query1354
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 20 22 6
        206 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0958 ordered_query1480
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 22 20 6
        138 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0960 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0395_1293 :
    rowColumnCheck integerGrams directData pair0395 1293 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair1293
    1293 pair_query1293.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair1293
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair1293
      6 14 23 28 0
      0 0 0 0
      pair_query0395.permutations pair_query1293.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair1293
        395 1293 68 1 12 5 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query1293
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0245 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 23 28 14
        174 3 2 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0425 ordered_query1890
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 28 23 14
        234 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0430 ordered_query1555
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 23 28 6
        234 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0961 ordered_query1882
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 28 23 6
        174 3 6 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0966 ordered_query1547
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0395_1460 :
    rowColumnCheck integerGrams directData pair0395 1460 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair1460
    1460 pair_query1460.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair1460
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair1460
      6 14 27 29 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0395.permutations pair_query1460.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair1460
        395 1460 68 1 12 15 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query1460
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0255 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 29 14
        170 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0429 ordered_query1957
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 29 27 14
        238 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0431 ordered_query1823
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 27 29 6
        238 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0965 ordered_query1949
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 29 27 6
        170 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0967 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0395_1580 :
    rowColumnCheck integerGrams directData pair0395 1580 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair1580
    1580 pair_query1580.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair1580
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair1580
      6 14 30 35 0
      0 0 0 0
      pair_query0395.permutations pair_query1580.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair1580
        395 1580 68 1 12 6 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query1580
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 30 35 14
        172 3 2 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0432 ordered_query2359
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 35 30 14
        232 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0437 ordered_query2024
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 30 35 6
        232 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0968 ordered_query2351
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 35 30 6
        172 3 6 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0973 ordered_query2016
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0395_1719 :
    rowColumnCheck integerGrams directData pair0395 1719 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair1719
    1719 pair_query1719.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair1719
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair1719
      6 14 34 36 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0395.permutations pair_query1719.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair1719
        395 1719 68 1 12 16 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query1719
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0256 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 36 14
        168 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0436 ordered_query2426
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 36 34 14
        236 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0438 ordered_query2292
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 34 36 6
        236 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0972 ordered_query2418
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 36 34 6
        168 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0974 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0395_1818 :
    rowColumnCheck integerGrams directData pair0395 1818 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair1818
    1818 pair_query1818.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair1818
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair1818
      6 14 37 42 0
      0 0 0 0
      pair_query0395.permutations pair_query1818.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair1818
        395 1818 68 1 12 7 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query1818
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 37 42 14
        141 3 2 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0439 ordered_query2828
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 42 37 14
        201 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0444 ordered_query2493
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 37 42 6
        201 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0975 ordered_query2820
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 42 37 6
        141 3 6 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0980 ordered_query2485
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0395_1929 :
    rowColumnCheck integerGrams directData pair0395 1929 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair1929
    1929 pair_query1929.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair1929
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair1929
      6 14 41 43 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0395.permutations pair_query1929.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair1929
        395 1929 68 1 12 17 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query1929
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0257 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 43 14
        137 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0443 ordered_query2895
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 43 41 14
        205 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0445 ordered_query2761
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 41 43 6
        205 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0979 ordered_query2887
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 43 41 6
        137 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0981 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0395_2073 :
    rowColumnCheck integerGrams directData pair0395 2073 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair2073
    2073 pair_query2073.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair2073
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair2073
      6 14 47 52 0
      0 0 0 0
      pair_query0395.permutations pair_query2073.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair2073
        395 2073 68 1 12 8 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query2073
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0248 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 47 52 14
        157 3 2 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0449 ordered_query3498
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 52 47 14
        217 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0454 ordered_query3163
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 47 52 6
        217 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0985 ordered_query3490
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 52 47 6
        157 3 6 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0990 ordered_query3155
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0395_2144 :
    rowColumnCheck integerGrams directData pair0395 2144 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair2144
    2144 pair_query2144.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair2144
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair2144
      6 14 51 53 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0395.permutations pair_query2144.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair2144
        395 2144 68 1 12 18 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query2144
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0258 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 53 14
        153 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0453 ordered_query3565
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 53 51 14
        221 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0455 ordered_query3431
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 51 53 6
        221 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0989 ordered_query3557
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 53 51 6
        153 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0991 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0395_2228 :
    rowColumnCheck integerGrams directData pair0395 2228 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair2228
    2228 pair_query2228.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair2228
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair2228
      6 14 57 62 0
      0 0 0 0
      pair_query0395.permutations pair_query2228.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair2228
        395 2228 68 1 12 9 20
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query2228
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0249 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 57 62 14
        156 3 2 12 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0459 ordered_query4168
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 62 57 14
        216 3 6 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0464 ordered_query3833
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 57 62 6
        216 3 2 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0995 ordered_query4160
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 62 57 6
        156 3 6 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1000 ordered_query3825
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0115 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0395_2259 :
    rowColumnCheck integerGrams directData pair0395 2259 = true := by
  apply row_decoded_column integerGrams directData pair0395 pair2259
    2259 pair_query2259.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0395 pair2259
    23865452385123749400000000000 0 4
    ((-33059566747044684903782451726) + ((-7489015030229652671218965498) + ((-23712106366495503676889808639) + ((-23712106366495503676889808639) + (-7489015030229652671218965498)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0395 pair2259
      6 14 61 63 (-33059566747044684903782451726)
      (-7489015030229652671218965498) (-23712106366495503676889808639) (-23712106366495503676889808639) (-7489015030229652671218965498)
      pair_query0395.permutations pair_query2259.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0395 pair2259
        395 2259 68 1 12 19 20
        (-1) (-1) (-33059566747044684903782451726) (-33059566747044684903782451726)
        _ _ IntegerQuarticData.holo1 pair_query0395 pair_query2259
        holo_map068 holo_dim1 holo_nums1
        entry_holo1_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 61 63 14
        152 2 2 13 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query0463 ordered_query4235
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 63 61 14
        220 3 5 12 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0465 ordered_query4101
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0102 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 61 63 6
        220 3 6 13 18
        (-1) (-1) (-23712106366495503676889808639) (-23712106366495503676889808639) IntegerQuarticData.mixed3
        ordered_query0999 ordered_query4227
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0121 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 14 63 61 6
        152 2 4 11 28
        1 1 (-7489015030229652671218965498) (-7489015030229652671218965498) IntegerQuarticData.mixed2
        ordered_query1001 ordered_query4093
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0123 (by decide +kernel))
  · exact scalar065_12

theorem coefficient_0396_0009 :
    rowColumnCheck integerGrams directData pair0396 9 = true := by
  apply row_decoded_column integerGrams directData pair0396 pair0009
    9 pair_query0009.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair0009
    23865452385123749400000000000 0 4
    ((-43959003320686355992444273920) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + ((-12875701554952160401888931520) + (-12875701554952160401888931520)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0396 pair0009
      6 15 0 9 (-43959003320686355992444273920)
      (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520) (-12875701554952160401888931520)
      pair_query0396.permutations pair_query0009.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0396 pair0009
        396 9 76 2 12 0 14
        (-1) 1 43959003320686355992444273920 (-43959003320686355992444273920)
        _ _ IntegerQuarticData.holo2 pair_query0396 pair_query0009
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0168 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 9 15
        140 2 17 22 28
        1 (-1) 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query0402 ordered_query0618
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 0 15
        192 2 26 0 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query0411 ordered_query0015
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0728 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 0 9 6
        192 2 17 23 28
        1 1 (-12875701554952160401888931520) (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query1005 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 9 0 6
        140 2 27 0 28
        (-1) 1 12875701554952160401888931520 (-12875701554952160401888931520) IntegerQuarticData.mixed2
        ordered_query1014 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0756 (by decide +kernel))
  · exact scalar056_10

theorem coefficient_0396_0074 :
    rowColumnCheck integerGrams directData pair0396 74 = true := by
  apply row_decoded_column integerGrams directData pair0396 pair0074
    74 pair_query0074.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair0074
    23865452385123749400000000000 0 (-4)
    ((-48757056057902854962638029692) + (36054716399599463140659507423 + (36054716399599463140659507423 + (36054716399599463140659507423 + 36054716399599463140659507423))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0396 pair0074
      6 15 1 8 (-48757056057902854962638029692)
      36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423 36054716399599463140659507423
      pair_query0396.permutations pair_query0074.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0396 pair0074
        396 74 76 2 12 1 14
        (-1) 1 48757056057902854962638029692 (-48757056057902854962638029692)
        _ _ IntegerQuarticData.holo2 pair_query0396 pair_query0074
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 8 15
        132 2 18 20 28
        (-1) 1 (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0403 ordered_query0551
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0524 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 1 15
        200 2 25 8 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query0410 ordered_query0082
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0708 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 1 8 6
        200 2 19 20 28
        (-1) (-1) 36054716399599463140659507423 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1006 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0552 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 8 1 6
        132 2 25 9 28
        1 (-1) (-36054716399599463140659507423) 36054716399599463140659507423 IntegerQuarticData.mixed2
        ordered_query1013 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0709 (by decide +kernel))
  · exact scalar056_00

theorem coefficient_0396_0142 :
    rowColumnCheck integerGrams directData pair0396 142 = true := by
  apply row_decoded_column integerGrams directData pair0396 pair0142
    142 pair_query0142.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair0142
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0396 pair0142
      6 15 2 11 0
      0 0 0 0
      pair_query0396.permutations pair_query0142.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0396 pair0142
        396 142 76 2 12 8 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0396 pair_query0142
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0176 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 11 15
        4 1 12 23 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query0752
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0503 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 2 15
        72 2 26 8 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0413 ordered_query0149
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0736 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 2 11 6
        72 2 19 23 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1007 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0555 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 11 2 6
        4 1 33 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1016 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1322 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0396_0205 :
    rowColumnCheck integerGrams directData pair0396 205 = true := by
  apply row_decoded_column integerGrams directData pair0396 pair0205
    205 pair_query0205.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair0205
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0396 pair0205
      6 15 3 10 0
      0 0 0 0
      pair_query0396.permutations pair_query0205.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0396 pair0205
        396 205 76 2 12 9 14
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0396 pair_query0205
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0177 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 10 15
        12 2 18 22 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0405 ordered_query0685
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0526 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 3 15
        64 1 32 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query0216
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 3 10 6
        64 1 13 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1008 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0542 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 10 3 6
        12 2 27 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1015 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0765 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0396_0271 :
    rowColumnCheck integerGrams directData pair0396 271 = true := by
  apply row_decoded_column integerGrams directData pair0396 pair0271
    271 pair_query0271.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair0271
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0396 pair0271
      6 15 4 13 0
      0 0 0 0
      pair_query0396.permutations pair_query0271.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0396 pair0271
        396 271 76 2 12 10 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0396 pair_query0271
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0178 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 13 15
        136 1 11 23 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query0886
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0463 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 4 15
        196 2 22 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0415 ordered_query0283
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0636 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 4 13 6
        196 2 25 27 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1009 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0727 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 13 4 6
        136 1 33 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1018 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1321 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0396_0332 :
    rowColumnCheck integerGrams directData pair0396 332 = true := by
  apply row_decoded_column integerGrams directData pair0396 pair0332
    332 pair_query0332.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair0332
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0396 pair0332
      6 15 5 12 0
      0 0 0 0
      pair_query0396.permutations pair_query0332.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0396 pair0332
        396 332 76 2 12 11 14
        (-1) (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0396 pair_query0332
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0179 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 12 15
        128 1 21 3 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query0819
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0843 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 5 15
        204 2 21 22 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0414 ordered_query0350
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0610 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 5 12 6
        204 2 27 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1010 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0780 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 12 5 6
        128 1 13 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1017 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0551 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0396_0396 :
    rowColumnCheck integerGrams directData pair0396 396 = true := by
  apply row_decoded_column integerGrams directData pair0396 pair0396
    396 pair_query0396.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair0396
    23865452385123749400000000000 16 4
    (90672086112026664994692603660 + (7166327799605917331454024960 + (90690343455123246571199673210 + (90690343455123246571199673210 + 7166327799605917331454024960))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0396 pair0396
      6 15 6 15 90672086112026664994692603660
      7166327799605917331454024960 90690343455123246571199673210 90690343455123246571199673210 7166327799605917331454024960
      pair_query0396.permutations pair_query0396.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0396 pair0396
        396 396 76 2 12 12 14
        (-1) (-1) 90672086112026664994692603660 90672086112026664994692603660
        _ _ IntegerQuarticData.holo2 pair_query0396 pair_query0396
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0180 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 15 15
        0 0 6 15 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query1020
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0417 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 6 15
        76 2 22 22 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query0417 ordered_query0417
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0638 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 6 15 6
        76 2 27 27 28
        (-1) (-1) 90690343455123246571199673210 90690343455123246571199673210 IntegerQuarticData.mixed2
        ordered_query1011 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0783 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 15 6 6
        0 0 15 6 67
        1 1 7166327799605917331454024960 7166327799605917331454024960 IntegerQuarticData.mixed0
        ordered_query1020 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1011 (by decide +kernel))
  · exact scalar056_15

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0396_0455 :
    rowColumnCheck integerGrams directData pair0396 455 = true := by
  apply row_decoded_column integerGrams directData pair0396 pair0455
    455 pair_query0455.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair0455
    23865452385123749400000000000 0 4
    ((-85124018780224950679424991720) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + ((-2584447690067511730143752070) + (-2584447690067511730143752070)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0396 pair0455
      6 15 7 14 (-85124018780224950679424991720)
      (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070) (-2584447690067511730143752070)
      pair_query0396.permutations pair_query0455.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0396 pair0455
        396 455 76 2 12 13 14
        (-1) (-1) (-85124018780224950679424991720) (-85124018780224950679424991720)
        _ _ IntegerQuarticData.holo2 pair_query0396 pair_query0455
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0181 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 14 15
        8 1 21 23 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0409 ordered_query0953
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0863 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 7 15
        68 1 22 23 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query0416 ordered_query0484
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0903 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 7 14 6
        68 1 33 32 40
        (-1) (-1) (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1012 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1352 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 14 7 6
        8 1 33 31 40
        1 1 (-2584447690067511730143752070) (-2584447690067511730143752070) IntegerQuarticData.mixed1
        ordered_query1019 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1351 (by decide +kernel))
  · exact scalar056_11

theorem coefficient_0396_1007 :
    rowColumnCheck integerGrams directData pair0396 1007 = true := by
  apply row_decoded_column integerGrams directData pair0396 pair1007
    1007 pair_query1007.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair1007
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0396 pair1007
      6 15 17 21 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0396.permutations pair_query1007.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0396 pair1007
        396 1007 76 2 12 2 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0396 pair_query1007
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0170 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 17 21 15
        134 3 3 12 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0419 ordered_query1422
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 21 17 15
        202 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0423 ordered_query1154
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 17 21 6
        202 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1022 ordered_query1413
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 21 17 6
        134 3 6 10 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1026 ordered_query1145
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0396_1336 :
    rowColumnCheck integerGrams directData pair0396 1336 = true := by
  apply row_decoded_column integerGrams directData pair0396 pair1336
    1336 pair_query1336.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair1336
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0396 pair1336
      6 15 24 28 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0396.permutations pair_query1336.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0396 pair1336
        396 1336 76 2 12 3 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0396 pair_query1336
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0171 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 24 28 15
        166 3 3 12 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0426 ordered_query1891
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 28 24 15
        234 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0430 ordered_query1623
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 24 28 6
        234 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1029 ordered_query1882
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 28 24 6
        166 3 6 10 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1033 ordered_query1614
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0396_1616 :
    rowColumnCheck integerGrams directData pair0396 1616 = true := by
  apply row_decoded_column integerGrams directData pair0396 pair1616
    1616 pair_query1616.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair1616
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0396 pair1616
      6 15 31 35 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0396.permutations pair_query1616.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0396 pair1616
        396 1616 76 2 12 4 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0396 pair_query1616
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 31 35 15
        164 3 3 12 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0433 ordered_query2360
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 35 31 15
        232 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0437 ordered_query2092
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 31 35 6
        232 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1036 ordered_query2351
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 35 31 6
        164 3 6 10 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1040 ordered_query2083
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0396_1847 :
    rowColumnCheck integerGrams directData pair0396 1847 = true := by
  apply row_decoded_column integerGrams directData pair0396 pair1847
    1847 pair_query1847.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair1847
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0396 pair1847
      6 15 38 42 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0396.permutations pair_query1847.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0396 pair1847
        396 1847 76 2 12 5 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0396 pair_query1847
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0173 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 38 42 15
        133 3 3 12 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0440 ordered_query2829
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 42 38 15
        201 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0444 ordered_query2561
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 38 42 6
        201 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1043 ordered_query2820
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 42 38 6
        133 3 6 10 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1047 ordered_query2552
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0396_2092 :
    rowColumnCheck integerGrams directData pair0396 2092 = true := by
  apply row_decoded_column integerGrams directData pair0396 pair2092
    2092 pair_query2092.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair2092
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0396 pair2092
      6 15 48 52 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0396.permutations pair_query2092.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0396 pair2092
        396 2092 76 2 12 6 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0396 pair_query2092
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 48 52 15
        149 3 3 12 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0450 ordered_query3499
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 52 48 15
        217 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0454 ordered_query3231
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 48 52 6
        217 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1053 ordered_query3490
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 52 48 6
        149 3 6 10 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1057 ordered_query3222
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0396_2237 :
    rowColumnCheck integerGrams directData pair0396 2237 = true := by
  apply row_decoded_column integerGrams directData pair0396 pair2237
    2237 pair_query2237.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0396 pair2237
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0396 pair2237
      6 15 58 62 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0396.permutations pair_query2237.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0396 pair2237
        396 2237 76 2 12 7 14
        (-1) 1 (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0396 pair_query2237
        holo_map076 holo_dim2 holo_nums2
        entry_holo2_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 58 62 15
        148 3 3 12 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0460 ordered_query4169
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0066 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 62 58 15
        216 3 6 9 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0464 ordered_query3901
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0117 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 58 62 6
        216 3 4 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1063 ordered_query4160
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 15 62 58 6
        148 3 6 10 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1067 ordered_query3892
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0118 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0397_0151 :
    rowColumnCheck integerGrams directData pair0397 151 = true := by
  apply row_decoded_column integerGrams directData pair0397 pair0151
    151 pair_query0151.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0397 pair0151
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0397 pair0151
      6 16 2 20 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0397.permutations pair_query0151.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0397 pair0151
        397 151 142 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0397 pair_query0151
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 20 16
        4 1 12 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0404 ordered_query1356
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0494 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 2 16
        138 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0422 ordered_query0150
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 2 20 6
        138 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1074 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 20 2 6
        4 1 4 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1092 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0162 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0397_0276 :
    rowColumnCheck integerGrams directData pair0397 276 = true := by
  apply row_decoded_column integerGrams directData pair0397 pair0276
    276 pair_query0276.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0397 pair0276
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0397 pair0276
      6 16 4 18 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0397.permutations pair_query0276.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0397 pair0276
        397 276 142 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0397 pair_query0276
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 18 16
        136 1 11 14 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0406 ordered_query1222
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0454 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 4 16
        6 2 3 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0420 ordered_query0284
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 4 18 6
        6 2 10 12 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1076 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 18 4 6
        136 1 4 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1090 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0161 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0397_0339 :
    rowColumnCheck integerGrams directData pair0397 339 = true := by
  apply row_decoded_column integerGrams directData pair0397 pair0339
    339 pair_query0339.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0397 pair0339
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0397 pair0339
      6 16 5 19 0
      0 0 0 0
      pair_query0397.permutations pair_query0339.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0397 pair0339
        397 339 142 3 2 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0397 pair_query0339
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 19 16
        128 1 21 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query1289
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0854 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 19 5 16
        14 3 3 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0421 ordered_query0351
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 5 19 6
        14 3 7 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1077 ordered_query1279
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 19 5 6
        128 1 4 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1091 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0191 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0397_0397 :
    rowColumnCheck integerGrams directData pair0397 397 = true := by
  apply row_decoded_column integerGrams directData pair0397 pair0397
    397 pair_query0397.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0397 pair0397
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0397 pair0397
      6 16 6 16 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query0397.permutations pair_query0397.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0397 pair0397
        397 397 142 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0397 pair_query0397
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 16 16
        0 0 6 16 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0408 ordered_query1088
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0418 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 16 6 16
        142 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query0418 ordered_query0418
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 6 16 6
        142 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1078 ordered_query1078
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 16 6 6
        0 0 16 6 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1088 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1078 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_0397_0458 :
    rowColumnCheck integerGrams directData pair0397 458 = true := by
  apply row_decoded_column integerGrams directData pair0397 pair0458
    458 pair_query0458.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0397 pair0458
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0397 pair0458
      6 16 7 17 0
      0 0 0 0
      pair_query0397.permutations pair_query0458.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0397 pair0458
        397 458 142 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0397 pair_query0458
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 17 16
        8 1 21 14 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query1155
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0854 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 17 7 16
        134 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0419 ordered_query0485
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 7 17 6
        134 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1079 ordered_query1145
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 17 7 6
        8 1 4 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1089 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0191 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0397_0637 :
    rowColumnCheck integerGrams directData pair0397 637 = true := by
  apply row_decoded_column integerGrams directData pair0397 pair0637
    637 pair_query0637.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0397 pair0637
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0397 pair0637
      6 16 10 22 0
      0 0 0 0
      pair_query0397.permutations pair_query0637.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0397 pair0637
        397 637 142 3 2 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0397 pair_query0637
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 22 16
        64 1 32 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query1490
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1294 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 22 10 16
        206 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0424 ordered_query0686
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 10 22 6
        206 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1082 ordered_query1480
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 22 10 6
        64 1 4 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1094 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0182 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0397_0854 :
    rowColumnCheck integerGrams directData pair0397 854 = true := by
  apply row_decoded_column integerGrams directData pair0397 pair0854
    854 pair_query0854.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0397 pair0854
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0397 pair0854
      6 16 14 21 0
      0 0 0 0
      pair_query0397.permutations pair_query0854.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0397 pair0854
        397 854 142 3 2 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0397 pair_query0854
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 21 16
        68 1 22 14 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query1423
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0894 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 21 14 16
        202 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0423 ordered_query0954
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 14 21 6
        202 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1086 ordered_query1413
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 21 14 6
        68 1 4 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1093 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0192 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0397_1384 :
    rowColumnCheck integerGrams directData pair0397 1384 = true := by
  apply row_decoded_column integerGrams directData pair0397 pair1384
    1384 pair_query1384.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0397 pair1384
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0397 pair1384
      6 16 25 34 0
      0 0 0 0
      pair_query0397.permutations pair_query1384.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0397 pair1384
        397 1384 142 3 2 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0397 pair_query1384
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 34 16
        38 2 3 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0427 ordered_query2294
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 25 16
        168 2 2 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0436 ordered_query1691
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 25 34 6
        168 2 24 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1097 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0683 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 34 25 6
        38 2 20 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1106 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0572 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0397_1463 :
    rowColumnCheck integerGrams directData pair0397 1463 = true := by
  apply row_decoded_column integerGrams directData pair0397 pair1463
    1463 pair_query1463.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0397 pair1463
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0397 pair1463
      6 16 27 32 0
      0 0 0 0
      pair_query0397.permutations pair_query1463.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0397 pair1463
        397 1463 142 3 2 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0397 pair_query1463
        holo_map142 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 32 16
        170 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0429 ordered_query2160
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 27 16
        36 2 3 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0434 ordered_query1825
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 27 32 6
        36 2 24 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1099 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0684 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 16 32 27 6
        170 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1104 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0398_0215 :
    rowColumnCheck integerGrams directData pair0398 215 = true := by
  apply row_decoded_column integerGrams directData pair0398 pair0215
    215 pair_query0215.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0398 pair0215
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0398 pair0215
      6 17 3 20 0
      0 0 0 0
      pair_query0398.permutations pair_query0215.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0398 pair0215
        398 215 134 3 3 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0398 pair_query0215
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 20 17
        12 2 18 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0405 ordered_query1357
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 3 17
        138 2 2 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0422 ordered_query0218
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 3 20 6
        138 2 18 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1142 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 20 3 6
        12 2 2 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1159 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0065 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0398_0277 :
    rowColumnCheck integerGrams directData pair0398 277 = true := by
  apply row_decoded_column integerGrams directData pair0398 pair0277
    277 pair_query0277.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0398 pair0277
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0398 pair0277
      6 17 4 19 0
      0 0 0 0
      pair_query0398.permutations pair_query0277.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0398 pair0277
        398 277 134 3 3 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0398 pair_query0277
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 19 17
        136 1 11 34 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query1290
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0474 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 19 4 17
        14 3 3 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0421 ordered_query0285
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 4 19 6
        14 3 8 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1143 ordered_query1279
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 19 4 6
        136 1 24 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1158 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0961 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0398_0338 :
    rowColumnCheck integerGrams directData pair0398 338 = true := by
  apply row_decoded_column integerGrams directData pair0398 pair0338
    338 pair_query0338.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0398 pair0338
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0398 pair0338
      6 17 5 18 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0398.permutations pair_query0338.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0398 pair0338
        398 338 134 3 3 4 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0398 pair_query0338
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 18 17
        128 1 21 24 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query1223
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0864 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 5 17
        6 2 3 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0420 ordered_query0352
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 5 18 6
        6 2 11 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1144 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 18 5 6
        128 1 34 31 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1157 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1391 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0398_0398 :
    rowColumnCheck integerGrams directData pair0398 398 = true := by
  apply row_decoded_column integerGrams directData pair0398 pair0398
    398 pair_query0398.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0398 pair0398
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0398 pair0398
      6 17 6 17 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0398.permutations pair_query0398.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0398 pair0398
        398 398 134 3 3 3 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0398 pair_query0398
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 17 17
        0 0 6 17 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query1156
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0419 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 17 6 17
        134 3 3 3 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0419 ordered_query0419
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 6 17 6
        134 3 10 10 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1145 ordered_query1145
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 17 6 6
        0 0 17 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1156 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1145 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0398_0457 :
    rowColumnCheck integerGrams directData pair0398 457 = true := by
  apply row_decoded_column integerGrams directData pair0398 pair0457
    457 pair_query0457.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0398 pair0457
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0398 pair0457
      6 17 7 16 0
      0 0 0 0
      pair_query0398.permutations pair_query0457.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0398 pair0457
        398 457 134 3 3 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0398 pair_query0457
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 16 17
        8 1 21 4 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query1089
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0844 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 16 7 17
        142 3 2 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0418 ordered_query0486
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 7 16 6
        142 3 9 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1146 ordered_query1078
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 16 7 6
        8 1 14 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1155 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0591 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0398_0693 :
    rowColumnCheck integerGrams directData pair0398 693 = true := by
  apply row_decoded_column integerGrams directData pair0398 pair0693
    693 pair_query0693.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0398 pair0693
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0398 pair0693
      6 17 11 22 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0398.permutations pair_query0693.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0398 pair0693
        398 693 134 3 3 5 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0398 pair_query0693
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 22 17
        72 2 26 11 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0413 ordered_query1491
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0739 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 22 11 17
        206 3 5 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0424 ordered_query0754
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 11 22 6
        206 3 9 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1150 ordered_query1480
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 22 11 6
        72 2 2 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1161 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0079 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0398_0906 :
    rowColumnCheck integerGrams directData pair0398 906 = true := by
  apply row_decoded_column integerGrams directData pair0398 pair0906
    906 pair_query0906.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0398 pair0906
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0398 pair0906
      6 17 15 21 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0398.permutations pair_query0906.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0398 pair0906
        398 906 134 3 3 6 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0398 pair_query0906
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 21 17
        76 2 22 11 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0417 ordered_query1424
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0627 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 21 15 17
        202 3 6 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0423 ordered_query1022
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 15 21 6
        202 3 9 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1154 ordered_query1413
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 21 15 6
        76 2 2 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1160 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0083 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0398_1425 :
    rowColumnCheck integerGrams directData pair0398 1425 = true := by
  apply row_decoded_column integerGrams directData pair0398 pair1425
    1425 pair_query1425.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0398 pair1425
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0398 pair1425
      6 17 26 34 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query0398.permutations pair_query1425.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0398 pair1425
        398 1425 134 3 3 7 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0398 pair_query1425
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 26 34 17
        46 3 3 17 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0428 ordered_query2295
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 26 17
        168 2 2 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0436 ordered_query1759
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 26 34 6
        168 2 26 11 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1165 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0739 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 34 26 6
        46 3 14 10 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1173 ordered_query1748
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
  · exact scalar056_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0398_1464 :
    rowColumnCheck integerGrams directData pair0398 1464 = true := by
  apply row_decoded_column integerGrams directData pair0398 pair1464
    1464 pair_query1464.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0398 pair1464
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0398 pair1464
      6 17 27 33 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0398.permutations pair_query1464.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0398 pair1464
        398 1464 134 3 3 8 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0398 pair_query1464
        holo_map134 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 33 17
        170 2 2 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0429 ordered_query2228
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 33 27 17
        44 3 3 15 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0435 ordered_query1826
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 27 33 6
        44 3 16 10 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1166 ordered_query2217
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 17 33 27 6
        170 2 22 11 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1172 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0627 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0399_0020 :
    rowColumnCheck integerGrams directData pair0399 20 = true := by
  apply row_decoded_column integerGrams directData pair0399 pair0020
    20 pair_query0020.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0399 pair0020
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0399 pair0020
      6 18 0 20 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0399.permutations pair_query0020.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0399 pair0020
        399 20 6 2 3 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0399 pair_query0020
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 20 18
        140 2 17 11 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0402 ordered_query1358
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 0 18
        138 2 2 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0422 ordered_query0018
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 0 20 6
        138 2 17 11 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1206 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 20 0 6
        140 2 2 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1226 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0056 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0399_0274 :
    rowColumnCheck integerGrams directData pair0399 274 = true := by
  apply row_decoded_column integerGrams directData pair0399 pair0274
    274 pair_query0274.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0399 pair0274
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0399 pair0274
      6 18 4 16 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0399.permutations pair_query0274.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0399 pair0274
        399 274 6 2 3 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0399 pair_query0274
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 16 18
        136 1 11 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query1090
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 16 4 18
        142 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0418 ordered_query0286
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 4 16 6
        142 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1210 ordered_query1078
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 16 4 6
        136 1 14 1 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1222 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0561 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0399_0337 :
    rowColumnCheck integerGrams directData pair0399 337 = true := by
  apply row_decoded_column integerGrams directData pair0399 pair0337
    337 pair_query0337.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0399 pair0337
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0399 pair0337
      6 18 5 17 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0399.permutations pair_query0337.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0399 pair0337
        399 337 6 2 3 2 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0399 pair_query0337
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 17 18
        128 1 21 34 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0407 ordered_query1157
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0874 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 17 5 18
        134 3 3 4 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0419 ordered_query0353
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 5 17 6
        134 3 9 10 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1211 ordered_query1145
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 17 5 6
        128 1 24 31 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1223 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0991 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0399_0399 :
    rowColumnCheck integerGrams directData pair0399 399 = true := by
  apply row_decoded_column integerGrams directData pair0399 pair0399
    399 pair_query0399.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0399 pair0399
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0399 pair0399
      6 18 6 18 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0399.permutations pair_query0399.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0399 pair0399
        399 399 6 2 3 3 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0399 pair_query0399
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 18 18
        0 0 6 18 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query1224
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0420 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 6 18
        6 2 3 3 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query0420 ordered_query0420
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 6 18 6
        6 2 12 12 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1212 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 18 6 6
        0 0 18 6 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1224 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1212 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0399_0460 :
    rowColumnCheck integerGrams directData pair0399 460 = true := by
  apply row_decoded_column integerGrams directData pair0399 pair0460
    460 pair_query0460.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0399 pair0460
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0399 pair0460
      6 18 7 19 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0399.permutations pair_query0460.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0399 pair0460
        399 460 6 2 3 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0399 pair_query0460
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 19 18
        8 1 21 34 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0409 ordered_query1291
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0874 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 19 7 18
        14 3 3 4 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0421 ordered_query0487
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 7 19 6
        14 3 9 10 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1213 ordered_query1279
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 19 7 6
        8 1 24 31 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1225 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0991 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0399_0522 :
    rowColumnCheck integerGrams directData pair0399 522 = true := by
  apply row_decoded_column integerGrams directData pair0399 pair0522
    522 pair_query0522.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0399 pair0522
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0399 pair0522
      6 18 8 22 0
      0 0 0 0
      pair_query0399.permutations pair_query0522.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0399 pair0522
        399 522 6 2 3 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0399 pair_query0522
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 22 18
        200 2 25 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0410 ordered_query1492
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0711 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 22 8 18
        206 3 5 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0424 ordered_query0554
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 8 22 6
        206 3 8 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1214 ordered_query1480
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 22 8 6
        200 2 2 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1228 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0076 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0399_0747 :
    rowColumnCheck integerGrams directData pair0399 747 = true := by
  apply row_decoded_column integerGrams directData pair0399 pair0747
    747 pair_query0747.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0399 pair0747
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0399 pair0747
      6 18 12 21 0
      0 0 0 0
      pair_query0399.permutations pair_query0747.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0399 pair0747
        399 747 6 2 3 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0399 pair_query0747
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 21 18
        204 2 21 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0414 ordered_query1425
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 21 12 18
        202 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0423 ordered_query0822
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 12 21 6
        202 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1218 ordered_query1413
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 21 12 6
        204 2 2 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1227 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0080 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0399_1299 :
    rowColumnCheck integerGrams directData pair0399 1299 = true := by
  apply row_decoded_column integerGrams directData pair0399 pair1299
    1299 pair_query1299.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0399 pair1299
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0399 pair1299
      6 18 23 34 0
      0 0 0 0
      pair_query0399.permutations pair_query1299.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0399 pair1299
        399 1299 6 2 3 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0399 pair_query1299
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 23 34 18
        174 3 2 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0425 ordered_query2296
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 23 18
        168 2 2 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0436 ordered_query1559
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 23 34 6
        168 2 25 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1229 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0711 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 34 23 6
        174 3 14 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1240 ordered_query1547
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0399_1461 :
    rowColumnCheck integerGrams directData pair0399 1461 = true := by
  apply row_decoded_column integerGrams directData pair0399 pair1461
    1461 pair_query1461.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0399 pair1461
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0399 pair1461
      6 18 27 30 0
      0 0 0 0
      pair_query0399.permutations pair_query1461.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0399 pair1461
        399 1461 6 2 3 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0399 pair_query1461
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 30 18
        170 2 2 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0429 ordered_query2028
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 30 27 18
        172 3 2 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0432 ordered_query1827
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 27 30 6
        172 3 16 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1233 ordered_query2016
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 30 27 6
        170 2 21 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1236 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0599 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0399_1506 :
    rowColumnCheck integerGrams directData pair0399 1506 = true := by
  apply row_decoded_column integerGrams directData pair0399 pair1506
    1506 pair_query1506.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0399 pair1506
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0399 pair1506
      6 18 28 36 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0399.permutations pair_query1506.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0399 pair1506
        399 1506 6 2 3 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0399 pair_query1506
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 28 36 18
        234 3 6 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0430 ordered_query2430
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 36 28 18
        236 3 5 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0438 ordered_query1894
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 28 36 6
        236 3 16 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1234 ordered_query2418
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 36 28 6
        234 3 14 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1242 ordered_query1882
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0264 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0399_1543 :
    rowColumnCheck integerGrams directData pair0399 1543 = true := by
  apply row_decoded_column integerGrams directData pair0399 pair1543
    1543 pair_query1543.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0399 pair1543
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0399 pair1543
      6 18 29 35 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0399.permutations pair_query1543.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0399 pair1543
        399 1543 6 2 3 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0399 pair_query1543
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 29 35 18
        238 3 5 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0431 ordered_query2363
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 35 29 18
        232 3 6 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0437 ordered_query1961
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 29 35 6
        232 3 16 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1235 ordered_query2351
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 35 29 6
        238 3 14 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1241 ordered_query1949
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
  · exact scalar063_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0399_1930 :
    rowColumnCheck integerGrams directData pair0399 1930 = true := by
  apply row_decoded_column integerGrams directData pair0399 pair1930
    1930 pair_query1930.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0399 pair1930
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0399 pair1930
      6 18 41 44 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0399.permutations pair_query1930.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0399 pair1930
        399 1930 6 2 3 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0399 pair_query1930
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 44 18
        137 2 2 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0443 ordered_query2966
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 44 41 18
        143 4 0 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0446 ordered_query2765
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 41 44 6
        143 4 1 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1247 ordered_query2954
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 44 41 6
        137 2 5 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1250 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0151 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0399_2145 :
    rowColumnCheck integerGrams directData pair0399 2145 = true := by
  apply row_decoded_column integerGrams directData pair0399 pair2145
    2145 pair_query2145.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0399 pair2145
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0399 pair2145
      6 18 51 54 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0399.permutations pair_query2145.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0399 pair2145
        399 2145 6 2 3 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0399 pair_query2145
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 54 18
        153 2 2 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0453 ordered_query3636
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 54 51 18
        159 4 0 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0456 ordered_query3435
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 51 54 6
        159 4 1 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1257 ordered_query3624
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 54 51 6
        153 2 5 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1260 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0151 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0399_2260 :
    rowColumnCheck integerGrams directData pair0399 2260 = true := by
  apply row_decoded_column integerGrams directData pair0399 pair2260
    2260 pair_query2260.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0399 pair2260
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0399 pair2260
      6 18 61 64 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0399.permutations pair_query2260.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0399 pair2260
        399 2260 6 2 3 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0399 pair_query2260
        holo_map006 holo_dim2 holo_nums2
        entry_holo2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 61 64 18
        152 2 2 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0463 ordered_query4306
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 64 61 18
        158 4 0 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0466 ordered_query4105
        mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 61 64 6
        158 4 1 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1267 ordered_query4294
        mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 18 64 61 6
        152 2 5 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1270 ordered_query4093
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0151 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0400_0086 :
    rowColumnCheck integerGrams directData pair0400 86 = true := by
  apply row_decoded_column integerGrams directData pair0400 pair0086
    86 pair_query0086.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0400 pair0086
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0400 pair0086
      6 19 1 20 0
      0 0 0 0
      pair_query0400.permutations pair_query0086.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0400 pair0086
        400 86 14 3 3 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0400 pair_query0086
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 20 19
        132 2 18 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0403 ordered_query1359
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 1 19
        138 2 2 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0422 ordered_query0086
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 1 20 6
        138 2 19 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1274 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0543 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 20 1 6
        132 2 2 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1293 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0065 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0400_0275 :
    rowColumnCheck integerGrams directData pair0400 275 = true := by
  apply row_decoded_column integerGrams directData pair0400 pair0275
    275 pair_query0275.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0400 pair0275
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0400 pair0275
      6 19 4 17 0
      0 0 0 0
      pair_query0400.permutations pair_query0275.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0400 pair0275
        400 275 14 3 3 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0400 pair_query0275
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 17 19
        136 1 11 24 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query1158
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0464 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 17 4 19
        134 3 3 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0419 ordered_query0287
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 4 17 6
        134 3 8 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1277 ordered_query1145
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 17 4 6
        136 1 34 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1290 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1361 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0400_0336 :
    rowColumnCheck integerGrams directData pair0400 336 = true := by
  apply row_decoded_column integerGrams directData pair0400 pair0336
    336 pair_query0336.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0400 pair0336
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0400 pair0336
      6 19 5 16 0
      0 0 0 0
      pair_query0400.permutations pair_query0336.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0400 pair0336
        400 336 14 3 3 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0400 pair_query0336
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 16 19
        128 1 21 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query1091
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0844 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 16 5 19
        142 3 2 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0418 ordered_query0354
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 5 16 6
        142 3 10 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1278 ordered_query1078
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 16 5 6
        128 1 14 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1289 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0591 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0400_0400 :
    rowColumnCheck integerGrams directData pair0400 400 = true := by
  apply row_decoded_column integerGrams directData pair0400 pair0400
    400 pair_query0400.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0400 pair0400
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0400 pair0400
      6 19 6 19 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0400.permutations pair_query0400.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0400 pair0400
        400 400 14 3 3 3 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0400 pair_query0400
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 19 19
        0 0 6 19 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query1292
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0421 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 19 6 19
        14 3 3 3 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0421 ordered_query0421
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 6 19 6
        14 3 10 10 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1279 ordered_query1279
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 19 6 6
        0 0 19 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1292 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1279 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0400_0459 :
    rowColumnCheck integerGrams directData pair0400 459 = true := by
  apply row_decoded_column integerGrams directData pair0400 pair0459
    459 pair_query0459.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0400 pair0459
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0400 pair0459
      6 19 7 18 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0400.permutations pair_query0459.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0400 pair0459
        400 459 14 3 3 4 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0400 pair_query0459
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 18 19
        8 1 21 24 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query1225
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0864 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 7 19
        6 2 3 4 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0420 ordered_query0488
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 7 18 6
        6 2 13 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1280 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0376 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 18 7 6
        8 1 34 31 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1291 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1391 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0400_0580 :
    rowColumnCheck integerGrams directData pair0400 580 = true := by
  apply row_decoded_column integerGrams directData pair0400 pair0580
    580 pair_query0580.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0400 pair0580
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0400 pair0580
      6 19 9 22 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0400.permutations pair_query0580.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0400 pair0580
        400 580 14 3 3 5 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0400 pair_query0580
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 22 19
        192 2 26 11 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0411 ordered_query1493
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0739 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 22 9 19
        206 3 5 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0424 ordered_query0622
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 9 22 6
        206 3 10 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1282 ordered_query1480
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 22 9 6
        192 2 2 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1295 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0079 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0400_0801 :
    rowColumnCheck integerGrams directData pair0400 801 = true := by
  apply row_decoded_column integerGrams directData pair0400 pair0801
    801 pair_query0801.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0400 pair0801
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0400 pair0801
      6 19 13 21 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0400.permutations pair_query0801.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0400 pair0801
        400 801 14 3 3 6 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0400 pair_query0801
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 21 19
        196 2 22 11 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0415 ordered_query1426
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0627 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 21 13 19
        202 3 6 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0423 ordered_query0890
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 13 21 6
        202 3 10 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1286 ordered_query1413
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 21 13 6
        196 2 2 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1294 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0083 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0400_1342 :
    rowColumnCheck integerGrams directData pair0400 1342 = true := by
  apply row_decoded_column integerGrams directData pair0400 pair1342
    1342 pair_query1342.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0400 pair1342
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0400 pair1342
      6 19 24 34 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0400.permutations pair_query1342.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0400 pair1342
        400 1342 14 3 3 7 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0400 pair_query1342
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 24 34 19
        166 3 3 17 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0426 ordered_query2297
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 24 19
        168 2 2 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0436 ordered_query1627
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 24 34 6
        168 2 27 11 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1297 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0767 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 34 24 6
        166 3 14 10 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1307 ordered_query1614
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_0400_1462 :
    rowColumnCheck integerGrams directData pair0400 1462 = true := by
  apply row_decoded_column integerGrams directData pair0400 pair1462
    1462 pair_query1462.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0400 pair1462
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0400 pair1462
      6 19 27 31 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0400.permutations pair_query1462.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0400 pair1462
        400 1462 14 3 3 8 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0400 pair_query1462
        holo_map014 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 31 19
        170 2 2 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0429 ordered_query2096
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 31 27 19
        164 3 3 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0433 ordered_query1828
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 27 31 6
        164 3 16 10 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1300 ordered_query2083
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 19 31 27 6
        170 2 23 11 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1304 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0655 (by decide +kernel))
  · exact scalar056_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0401_0018 :
    rowColumnCheck integerGrams directData pair0401 18 = true := by
  apply row_decoded_column integerGrams directData pair0401 pair0018
    18 pair_query0018.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0401 pair0018
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0401 pair0018
      6 20 0 18 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0401.permutations pair_query0018.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0401 pair0018
        401 18 138 2 2 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0401 pair_query0018
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 18 20
        140 2 17 2 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0402 ordered_query1226
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0478 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 0 20
        6 2 3 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0420 ordered_query0020
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 0 18 6
        6 2 17 12 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1340 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0488 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 18 0 6
        140 2 11 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1358 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0308 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0401_0085 :
    rowColumnCheck integerGrams directData pair0401 85 = true := by
  apply row_decoded_column integerGrams directData pair0401 pair0085
    85 pair_query0085.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0401 pair0085
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0401 pair0085
      6 20 1 19 0
      0 0 0 0
      pair_query0401.permutations pair_query0085.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0401 pair0085
        401 85 138 2 2 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0401 pair_query0085
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 19 20
        132 2 18 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0403 ordered_query1293
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0506 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 19 1 20
        14 3 3 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0421 ordered_query0087
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 1 19 6
        14 3 11 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1341 ordered_query1279
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 19 1 6
        132 2 11 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1359 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0401_0147 :
    rowColumnCheck integerGrams directData pair0401 147 = true := by
  apply row_decoded_column integerGrams directData pair0401 pair0147
    147 pair_query0147.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0401 pair0147
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0401 pair0147
      6 20 2 16 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0401.permutations pair_query0147.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0401 pair0147
        401 147 138 2 2 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0401 pair_query0147
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 16 20
        4 1 12 4 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query1092
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0484 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 16 2 20
        142 3 2 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0418 ordered_query0154
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 2 16 6
        142 3 11 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1342 ordered_query1078
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 16 2 6
        4 1 14 2 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1356 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0562 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0401_0212 :
    rowColumnCheck integerGrams directData pair0401 212 = true := by
  apply row_decoded_column integerGrams directData pair0401 pair0212
    212 pair_query0212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0401 pair0212
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0401 pair0212
      6 20 3 17 0
      0 0 0 0
      pair_query0401.permutations pair_query0212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0401 pair0212
        401 212 138 2 2 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0401 pair_query0212
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 17 20
        12 2 18 2 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0405 ordered_query1159
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0506 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 17 3 20
        134 3 3 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0419 ordered_query0221
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 3 17 6
        134 3 11 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1343 ordered_query1145
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 17 3 6
        12 2 11 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1357 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0317 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0401_0401 :
    rowColumnCheck integerGrams directData pair0401 401 = true := by
  apply row_decoded_column integerGrams directData pair0401 pair0401
    401 pair_query0401.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0401 pair0401
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0401 pair0401
      6 20 6 20 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0401.permutations pair_query0401.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0401 pair0401
        401 401 138 2 2 2 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0401 pair_query0401
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 20 20
        0 0 6 20 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query1360
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0422 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 6 20
        138 2 2 2 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query0422 ordered_query0422
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 6 20 6
        138 2 11 11 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1346 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 20 6 6
        0 0 20 6 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1360 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1346 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0401_0636 :
    rowColumnCheck integerGrams directData pair0401 636 = true := by
  apply row_decoded_column integerGrams directData pair0401 pair0636
    636 pair_query0636.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0401 pair0636
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0401 pair0636
      6 20 10 21 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0401.permutations pair_query0636.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0401 pair0636
        401 636 138 2 2 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0401 pair_query0636
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 21 20
        64 1 32 24 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0412 ordered_query1427
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1304 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 21 10 20
        202 3 6 5 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0423 ordered_query0690
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 10 21 6
        202 3 13 12 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1350 ordered_query1413
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 21 10 6
        64 1 34 22 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1361 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1382 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0401_0855 :
    rowColumnCheck integerGrams directData pair0401 855 = true := by
  apply row_decoded_column integerGrams directData pair0401 pair0855
    855 pair_query0855.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0401 pair0855
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0401 pair0855
      6 20 14 22 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0401.permutations pair_query0855.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0401 pair0855
        401 855 138 2 2 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0401 pair_query0855
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 22 20
        68 1 22 34 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0416 ordered_query1494
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0914 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 22 14 20
        206 3 5 6 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0424 ordered_query0958
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 14 22 6
        206 3 12 13 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1354 ordered_query1480
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 22 14 6
        68 1 24 32 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1362 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0992 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0401_1297 :
    rowColumnCheck integerGrams directData pair0401 1297 = true := by
  apply row_decoded_column integerGrams directData pair0401 pair1297
    1297 pair_query1297.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0401 pair1297
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0401 pair1297
      6 20 23 32 0
      0 0 0 0
      pair_query0401.permutations pair_query1297.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0401 pair1297
        401 1297 138 2 2 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0401 pair_query1297
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 23 32 20
        174 3 2 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0425 ordered_query2164
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 23 20
        36 2 3 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0434 ordered_query1561
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 23 32 6
        36 2 25 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1363 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0712 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 32 23 6
        174 3 15 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1372 ordered_query1547
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0277 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0401_1341 :
    rowColumnCheck integerGrams directData pair0401 1341 = true := by
  apply row_decoded_column integerGrams directData pair0401 pair1341
    1341 pair_query1341.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0401 pair1341
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0401 pair1341
      6 20 24 33 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0401.permutations pair_query1341.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0401 pair1341
        401 1341 138 2 2 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0401 pair_query1341
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 24 33 20
        166 3 3 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0426 ordered_query2231
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 33 24 20
        44 3 3 14 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0435 ordered_query1628
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 24 33 6
        44 3 17 10 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1364 ordered_query2217
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 33 24 6
        166 3 15 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1373 ordered_query1614
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0401_1380 :
    rowColumnCheck integerGrams directData pair0401 1380 = true := by
  apply row_decoded_column integerGrams directData pair0401 pair1380
    1380 pair_query1380.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0401 pair1380
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0401 pair1380
      6 20 25 30 0
      0 0 0 0
      pair_query0401.permutations pair_query1380.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0401 pair1380
        401 1380 138 2 2 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0401 pair_query1380
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 30 20
        38 2 3 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0427 ordered_query2030
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 30 25 20
        172 3 2 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0432 ordered_query1695
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 25 30 6
        172 3 17 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1365 ordered_query2016
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 30 25 6
        38 2 21 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1370 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0600 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0401_1422 :
    rowColumnCheck integerGrams directData pair0401 1422 = true := by
  apply row_decoded_column integerGrams directData pair0401 pair1422
    1422 pair_query1422.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0401 pair1422
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0401 pair1422
      6 20 26 31 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0401.permutations pair_query1422.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0401 pair1422
        401 1422 138 2 2 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0401 pair_query1422
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 26 31 20
        46 3 3 16 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0428 ordered_query2097
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 31 26 20
        164 3 3 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0433 ordered_query1762
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 26 31 6
        164 3 17 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1366 ordered_query2083
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 31 26 6
        46 3 15 10 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1371 ordered_query1748
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0401_1877 :
    rowColumnCheck integerGrams directData pair0401 1877 = true := by
  apply row_decoded_column integerGrams directData pair0401 pair1877
    1877 pair_query1877.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0401 pair1877
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0401 pair1877
      6 20 39 44 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0401.permutations pair_query1877.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0401 pair1877
        401 1877 138 2 2 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0401 pair_query1877
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 44 20
        5 2 3 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0441 ordered_query2968
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 44 39 20
        143 4 0 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0446 ordered_query2633
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 39 44 6
        143 4 2 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1379 ordered_query2954
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 44 39 6
        5 2 5 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1384 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0152 (by decide +kernel))
  · exact scalar063_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0401_2112 :
    rowColumnCheck integerGrams directData pair0401 2112 = true := by
  apply row_decoded_column integerGrams directData pair0401 pair2112
    2112 pair_query2112.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0401 pair2112
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0401 pair2112
      6 20 49 54 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0401.permutations pair_query2112.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0401 pair2112
        401 2112 138 2 2 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0401 pair_query2112
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 54 20
        21 2 3 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0451 ordered_query3638
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 54 49 20
        159 4 0 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0456 ordered_query3303
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 49 54 6
        159 4 2 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1389 ordered_query3624
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 54 49 6
        21 2 5 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1394 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0152 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0401_2247 :
    rowColumnCheck integerGrams directData pair0401 2247 = true := by
  apply row_decoded_column integerGrams directData pair0401 pair2247
    2247 pair_query2247.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0401 pair2247
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0401 pair2247
      6 20 59 64 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0401.permutations pair_query2247.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0401 pair2247
        401 2247 138 2 2 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0401 pair_query2247
        holo_map138 holo_dim2 holo_nums2
        entry_holo2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 64 20
        20 2 3 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0461 ordered_query4308
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 64 59 20
        158 4 0 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0466 ordered_query3973
        mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 59 64 6
        158 4 2 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1399 ordered_query4294
        mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 20 64 59 6
        20 2 5 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1404 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0152 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0402_0153 :
    rowColumnCheck integerGrams directData pair0402 153 = true := by
  apply row_decoded_column integerGrams directData pair0402 pair0153
    153 pair_query0153.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0402 pair0153
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0402 pair0153
      6 21 2 22 0
      0 0 0 0
      pair_query0402.permutations pair_query0153.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0402 pair0153
        402 153 202 3 6 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0402 pair_query0153
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 22 21
        4 1 12 34 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query1495
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0514 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 22 2 21
        206 3 5 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0424 ordered_query0155
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 2 22 6
        206 3 11 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1409 ordered_query1480
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 22 2 6
        4 1 24 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1429 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0962 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0402_0402 :
    rowColumnCheck integerGrams directData pair0402 402 = true := by
  apply row_decoded_column integerGrams directData pair0402 pair0402
    402 pair_query0402.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0402 pair0402
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0402 pair0402
      6 21 6 21 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0402.permutations pair_query0402.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0402 pair0402
        402 402 202 3 6 6 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0402 pair_query0402
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 21 21
        0 0 6 21 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query1428
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0423 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 21 6 21
        202 3 6 6 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0423 ordered_query0423
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 6 21 6
        202 3 12 12 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1413 ordered_query1413
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 21 6 6
        0 0 21 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1428 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1413 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0402_0635 :
    rowColumnCheck integerGrams directData pair0402 635 = true := by
  apply row_decoded_column integerGrams directData pair0402 pair0635
    635 pair_query0635.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0402 pair0635
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0402 pair0635
      6 21 10 20 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0402.permutations pair_query0635.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0402 pair0635
        402 635 202 3 6 5 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0402 pair_query0635
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 20 21
        64 1 32 34 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query1361
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1314 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 10 21
        138 2 2 3 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0422 ordered_query0691
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 10 20 6
        138 2 12 11 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1417 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 20 10 6
        64 1 24 22 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1427 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0982 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0402_0744 :
    rowColumnCheck integerGrams directData pair0402 744 = true := by
  apply row_decoded_column integerGrams directData pair0402 pair0744
    744 pair_query0744.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0402 pair0744
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0402 pair0744
      6 21 12 18 0
      0 0 0 0
      pair_query0402.permutations pair_query0744.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0402 pair0744
        402 744 202 3 6 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0402 pair_query0744
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 18 21
        204 2 21 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0414 ordered_query1227
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0590 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 12 21
        6 2 3 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0420 ordered_query0825
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 12 18 6
        6 2 18 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1419 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0516 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 18 12 6
        204 2 11 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1425 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0332 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0402_0799 :
    rowColumnCheck integerGrams directData pair0402 799 = true := by
  apply row_decoded_column integerGrams directData pair0402 pair0799
    799 pair_query0799.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0402 pair0799
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0402 pair0799
      6 21 13 19 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0402.permutations pair_query0799.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0402 pair0799
        402 799 202 3 6 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0402 pair_query0799
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 19 21
        196 2 22 2 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0415 ordered_query1294
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 19 13 21
        14 3 3 6 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0421 ordered_query0892
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 13 19 6
        14 3 12 10 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1420 ordered_query1279
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 19 13 6
        196 2 11 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1426 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0335 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0402_0849 :
    rowColumnCheck integerGrams directData pair0402 849 = true := by
  apply row_decoded_column integerGrams directData pair0402 pair0849
    849 pair_query0849.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0402 pair0849
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0402 pair0849
      6 21 14 16 0
      0 0 0 0
      pair_query0402.permutations pair_query0849.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0402 pair0849
        402 849 202 3 6 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0402 pair_query0849
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 16 21
        68 1 22 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query1093
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0884 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 16 14 21
        142 3 2 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0418 ordered_query0959
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 14 16 6
        142 3 12 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1421 ordered_query1078
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 16 14 6
        68 1 14 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1423 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0592 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0402_0902 :
    rowColumnCheck integerGrams directData pair0402 902 = true := by
  apply row_decoded_column integerGrams directData pair0402 pair0902
    902 pair_query0902.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0402 pair0902
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0402 pair0902
      6 21 15 17 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0402.permutations pair_query0902.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0402 pair0902
        402 902 202 3 6 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0402 pair_query0902
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 17 21
        76 2 22 2 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0417 ordered_query1160
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0618 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 17 15 21
        134 3 3 6 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0419 ordered_query1026
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 15 17 6
        134 3 12 10 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1422 ordered_query1145
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 17 15 6
        76 2 11 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1424 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0335 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0402_1386 :
    rowColumnCheck integerGrams directData pair0402 1386 = true := by
  apply row_decoded_column integerGrams directData pair0402 pair1386
    1386 pair_query1386.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0402 pair1386
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0402 pair1386
      6 21 25 36 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0402.permutations pair_query1386.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0402 pair1386
        402 1386 202 3 6 7 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0402 pair_query1386
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 36 21
        38 2 3 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0427 ordered_query2433
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 36 25 21
        236 3 5 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0438 ordered_query1696
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 25 36 6
        236 3 17 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1432 ordered_query2418
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 36 25 6
        38 2 22 12 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1443 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0628 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0402_1540 :
    rowColumnCheck integerGrams directData pair0402 1540 = true := by
  apply row_decoded_column integerGrams directData pair0402 pair1540
    1540 pair_query1540.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0402 pair1540
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0402 pair1540
      6 21 29 32 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0402.permutations pair_query1540.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0402 pair1540
        402 1540 202 3 6 8 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0402 pair_query1540
        holo_map202 holo_dim3 holo_nums3
        entry_holo3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 29 32 21
        238 3 5 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0431 ordered_query2165
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 29 21
        36 2 3 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0434 ordered_query1964
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 29 32 6
        36 2 26 12 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1436 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0740 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 21 32 29 6
        238 3 15 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1439 ordered_query1949
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0283 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_0403_0152 :
    rowColumnCheck integerGrams directData pair0403 152 = true := by
  apply row_decoded_column integerGrams directData pair0403 pair0152
    152 pair_query0152.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0403 pair0152
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0403 pair0152
      6 22 2 21 0
      0 0 0 0
      pair_query0403.permutations pair_query0152.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0403 pair0152
        403 152 206 3 5 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0403 pair_query0152
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 21 22
        4 1 12 24 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query1429
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0504 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 21 2 22
        202 3 6 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0423 ordered_query0156
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 2 21 6
        202 3 11 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1476 ordered_query1413
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 21 2 6
        4 1 34 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1495 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1362 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0403_0403 :
    rowColumnCheck integerGrams directData pair0403 403 = true := by
  apply row_decoded_column integerGrams directData pair0403 pair0403
    403 pair_query0403.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0403 pair0403
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0403 pair0403
      6 22 6 22 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0403.permutations pair_query0403.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0403 pair0403
        403 403 206 3 5 5 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0403 pair_query0403
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 22 22
        0 0 6 22 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query1496
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0424 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 22 6 22
        206 3 5 5 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0424 ordered_query0424
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 6 22 6
        206 3 13 13 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1480 ordered_query1480
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 22 6 6
        0 0 22 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1496 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1480 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0403_0518 :
    rowColumnCheck integerGrams directData pair0403 518 = true := by
  apply row_decoded_column integerGrams directData pair0403 pair0518
    518 pair_query0518.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0403 pair0518
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0403 pair0518
      6 22 8 18 0
      0 0 0 0
      pair_query0403.permutations pair_query0518.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0403 pair0518
        403 518 206 3 5 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0403 pair_query0518
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 18 22
        200 2 25 2 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0410 ordered_query1228
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0702 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 8 22
        6 2 3 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0420 ordered_query0558
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 8 18 6
        6 2 19 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1482 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0544 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 18 8 6
        200 2 11 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1492 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0328 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0403_0577 :
    rowColumnCheck integerGrams directData pair0403 577 = true := by
  apply row_decoded_column integerGrams directData pair0403 pair0577
    577 pair_query0577.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0403 pair0577
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0403 pair0577
      6 22 9 19 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0403.permutations pair_query0577.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0403 pair0577
        403 577 206 3 5 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0403 pair_query0577
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 19 22
        192 2 26 2 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0411 ordered_query1295
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0730 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 19 9 22
        14 3 3 5 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0421 ordered_query0625
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 9 19 6
        14 3 13 10 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1483 ordered_query1279
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 19 9 6
        192 2 11 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1493 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0331 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0403_0631 :
    rowColumnCheck integerGrams directData pair0403 631 = true := by
  apply row_decoded_column integerGrams directData pair0403 pair0631
    631 pair_query0631.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0403 pair0631
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0403 pair0631
      6 22 10 16 0
      0 0 0 0
      pair_query0403.permutations pair_query0631.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0403 pair0631
        403 631 206 3 5 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0403 pair_query0631
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 16 22
        64 1 32 4 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query1094
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1284 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 16 10 22
        142 3 2 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0418 ordered_query0692
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 10 16 6
        142 3 13 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1484 ordered_query1078
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 16 10 6
        64 1 14 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1490 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0582 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0403_0688 :
    rowColumnCheck integerGrams directData pair0403 688 = true := by
  apply row_decoded_column integerGrams directData pair0403 pair0688
    688 pair_query0688.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0403 pair0688
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0403 pair0688
      6 22 11 17 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0403.permutations pair_query0688.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0403 pair0688
        403 688 206 3 5 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0403 pair_query0688
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 17 22
        72 2 26 2 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0413 ordered_query1161
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0730 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 17 11 22
        134 3 3 5 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0419 ordered_query0759
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 11 17 6
        134 3 13 10 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1485 ordered_query1145
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 17 11 6
        72 2 11 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1491 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0331 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0403_0853 :
    rowColumnCheck integerGrams directData pair0403 853 = true := by
  apply row_decoded_column integerGrams directData pair0403 pair0853
    853 pair_query0853.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0403 pair0853
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0403 pair0853
      6 22 14 20 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0403.permutations pair_query0853.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0403 pair0853
        403 853 206 3 5 6 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0403 pair_query0853
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 20 22
        68 1 22 24 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query1362
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0904 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 14 22
        138 2 2 4 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0422 ordered_query0960
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 14 20 6
        138 2 13 11 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1488 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 20 14 6
        68 1 34 32 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1494 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1392 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0403_1385 :
    rowColumnCheck integerGrams directData pair0403 1385 = true := by
  apply row_decoded_column integerGrams directData pair0403 pair1385
    1385 pair_query1385.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0403 pair1385
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0403 pair1385
      6 22 25 35 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0403.permutations pair_query1385.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0403 pair1385
        403 1385 206 3 5 7 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0403 pair_query1385
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 35 22
        38 2 3 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0427 ordered_query2367
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 35 25 22
        232 3 6 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0437 ordered_query1697
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 25 35 6
        232 3 17 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1499 ordered_query2351
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 35 25 6
        38 2 23 12 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1509 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0656 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0403_1502 :
    rowColumnCheck integerGrams directData pair0403 1502 = true := by
  apply row_decoded_column integerGrams directData pair0403 pair1502
    1502 pair_query1502.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0403 pair1502
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0403 pair1502
      6 22 28 32 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query0403.permutations pair_query1502.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0403 pair1502
        403 1502 206 3 5 8 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0403 pair_query1502
        holo_map206 holo_dim3 holo_nums3
        entry_holo3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 28 32 22
        234 3 6 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0430 ordered_query2166
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 28 22
        36 2 3 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0434 ordered_query1898
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 28 32 6
        36 2 27 12 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1502 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0768 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 22 32 28 6
        234 3 15 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1506 ordered_query1882
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_0404_0158 :
    rowColumnCheck integerGrams directData pair0404 158 = true := by
  apply row_decoded_column integerGrams directData pair0404 pair0158
    158 pair_query0158.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0404 pair0158
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0404 pair0158
      6 23 2 27 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0404.permutations pair_query0158.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0404 pair0158
        404 158 174 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0404 pair_query0158
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 27 23
        4 1 12 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0404 ordered_query1832
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0495 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 2 23
        170 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0429 ordered_query0157
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 2 27 6
        170 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1543 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 27 2 6
        4 1 5 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1568 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0202 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0404_0283 :
    rowColumnCheck integerGrams directData pair0404 283 = true := by
  apply row_decoded_column integerGrams directData pair0404 pair0283
    283 pair_query0283.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0404 pair0283
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0404 pair0283
      6 23 4 25 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0404.permutations pair_query0283.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0404 pair0283
        404 283 174 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0404 pair_query0283
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 25 23
        136 1 11 15 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0406 ordered_query1698
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0455 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 4 23
        38 2 3 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0427 ordered_query0291
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 4 25 6
        38 2 10 12 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query1545 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 25 4 6
        136 1 5 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query1566 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0201 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0404_0346 :
    rowColumnCheck integerGrams directData pair0404 346 = true := by
  apply row_decoded_column integerGrams directData pair0404 pair0346
    346 pair_query0346.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0404 pair0346
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0404 pair0346
      6 23 5 26 0
      0 0 0 0
      pair_query0404.permutations pair_query0346.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0404 pair0346
        404 346 174 3 2 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0404 pair_query0346
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 26 23
        128 1 21 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query1765
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0855 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 26 5 23
        46 3 3 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0428 ordered_query0358
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 5 26 6
        46 3 7 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1546 ordered_query1748
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 26 5 6
        128 1 5 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1567 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0231 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0404_0404 :
    rowColumnCheck integerGrams directData pair0404 404 = true := by
  apply row_decoded_column integerGrams directData pair0404 pair0404
    404 pair_query0404.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0404 pair0404
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0404 pair0404
      6 23 6 23 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query0404.permutations pair_query0404.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0404 pair0404
        404 404 174 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0404 pair_query0404
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 23 23
        0 0 6 23 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0408 ordered_query1564
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0425 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 23 6 23
        174 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query0425 ordered_query0425
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 6 23 6
        174 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query1547 ordered_query1547
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 23 6 6
        0 0 23 6 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query1564 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1547 (by decide +kernel))
  · exact scalar036_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0404_0465 :
    rowColumnCheck integerGrams directData pair0404 465 = true := by
  apply row_decoded_column integerGrams directData pair0404 pair0465
    465 pair_query0465.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0404 pair0465
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0404 pair0465
      6 23 7 24 0
      0 0 0 0
      pair_query0404.permutations pair_query0465.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0404 pair0465
        404 465 174 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0404 pair_query0465
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 24 23
        8 1 21 15 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query1631
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0855 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 24 7 23
        166 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0426 ordered_query0492
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 7 24 6
        166 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1548 ordered_query1614
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 24 7 6
        8 1 5 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1565 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0231 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0404_0644 :
    rowColumnCheck integerGrams directData pair0404 644 = true := by
  apply row_decoded_column integerGrams directData pair0404 pair0644
    644 pair_query0644.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0404 pair0644
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0404 pair0644
      6 23 10 29 0
      0 0 0 0
      pair_query0404.permutations pair_query0644.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0404 pair0644
        404 644 174 3 2 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0404 pair_query0644
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 29 23
        64 1 32 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query1966
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 29 10 23
        238 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0431 ordered_query0693
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 10 29 6
        238 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1551 ordered_query1949
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 29 10 6
        64 1 5 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1570 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0222 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0404_0861 :
    rowColumnCheck integerGrams directData pair0404 861 = true := by
  apply row_decoded_column integerGrams directData pair0404 pair0861
    861 pair_query0861.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0404 pair0861
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0404 pair0861
      6 23 14 28 0
      0 0 0 0
      pair_query0404.permutations pair_query0861.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0404 pair0861
        404 861 174 3 2 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0404 pair_query0861
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 28 23
        68 1 22 15 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query1899
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0895 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 28 14 23
        234 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0430 ordered_query0961
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 14 28 6
        234 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1555 ordered_query1882
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 28 14 6
        68 1 5 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1569 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0232 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0404_1069 :
    rowColumnCheck integerGrams directData pair0404 1069 = true := by
  apply row_decoded_column integerGrams directData pair0404 pair1069
    1069 pair_query1069.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0404 pair1069
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0404 pair1069
      6 23 18 34 0
      0 0 0 0
      pair_query0404.permutations pair_query1069.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0404 pair1069
        404 1069 174 3 2 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0404 pair_query1069
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 34 23
        6 2 3 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0420 ordered_query2301
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 18 23
        168 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0436 ordered_query1229
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 18 34 6
        168 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1559 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 34 18 6
        6 2 20 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1575 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0572 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0404_1162 :
    rowColumnCheck integerGrams directData pair0404 1162 = true := by
  apply row_decoded_column integerGrams directData pair0404 pair1162
    1162 pair_query1162.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0404 pair1162
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0404 pair1162
      6 23 20 32 0
      0 0 0 0
      pair_query0404.permutations pair_query1162.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0404 pair1162
        404 1162 174 3 2 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0404 pair_query1162
        holo_map174 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 32 23
        138 2 2 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0422 ordered_query2167
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 20 23
        36 2 3 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0434 ordered_query1363
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 20 32 6
        36 2 20 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1561 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 23 32 20 6
        138 2 20 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1573 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0405_0222 :
    rowColumnCheck integerGrams directData pair0405 222 = true := by
  apply row_decoded_column integerGrams directData pair0405 pair0222
    222 pair_query0222.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0405 pair0222
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0405 pair0222
      6 24 3 27 0
      0 0 0 0
      pair_query0405.permutations pair_query0222.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0405 pair0222
        405 222 166 3 3 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0405 pair_query0222
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 27 24
        12 2 18 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0405 ordered_query1833
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0516 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 3 24
        170 2 2 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0429 ordered_query0225
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 3 27 6
        170 2 18 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1611 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 27 3 6
        12 2 3 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1635 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0093 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0405_0284 :
    rowColumnCheck integerGrams directData pair0405 284 = true := by
  apply row_decoded_column integerGrams directData pair0405 pair0284
    284 pair_query0284.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0405 pair0284
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0405 pair0284
      6 24 4 26 0
      0 0 0 0
      pair_query0405.permutations pair_query0284.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0405 pair0284
        405 284 166 3 3 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0405 pair_query0284
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 26 24
        136 1 11 35 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query1766
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0475 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 26 4 24
        46 3 3 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0428 ordered_query0292
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 4 26 6
        46 3 8 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1612 ordered_query1748
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 26 4 6
        136 1 25 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1634 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1001 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0405_0345 :
    rowColumnCheck integerGrams directData pair0405 345 = true := by
  apply row_decoded_column integerGrams directData pair0405 pair0345
    345 pair_query0345.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0405 pair0345
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0405 pair0345
      6 24 5 25 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0405.permutations pair_query0345.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0405 pair0345
        405 345 166 3 3 4 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0405 pair_query0345
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 25 24
        128 1 21 25 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query1699
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0865 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 5 24
        38 2 3 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0427 ordered_query0359
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 5 25 6
        38 2 11 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1613 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 25 5 6
        128 1 35 31 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1633 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1431 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0405_0405 :
    rowColumnCheck integerGrams directData pair0405 405 = true := by
  apply row_decoded_column integerGrams directData pair0405 pair0405
    405 pair_query0405.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0405 pair0405
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0405 pair0405
      6 24 6 24 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0405.permutations pair_query0405.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0405 pair0405
        405 405 166 3 3 3 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0405 pair_query0405
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 24 24
        0 0 6 24 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query1632
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0426 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 24 6 24
        166 3 3 3 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0426 ordered_query0426
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 6 24 6
        166 3 10 10 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1614 ordered_query1614
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 24 6 6
        0 0 24 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1632 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1614 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0405_0464 :
    rowColumnCheck integerGrams directData pair0405 464 = true := by
  apply row_decoded_column integerGrams directData pair0405 pair0464
    464 pair_query0464.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0405 pair0464
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0405 pair0464
      6 24 7 23 0
      0 0 0 0
      pair_query0405.permutations pair_query0464.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0405 pair0464
        405 464 166 3 3 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0405 pair_query0464
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 23 24
        8 1 21 5 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query1565
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0845 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 23 7 24
        174 3 2 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0425 ordered_query0493
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 7 23 6
        174 3 9 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1615 ordered_query1547
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 23 7 6
        8 1 15 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1631 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0631 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0405_0700 :
    rowColumnCheck integerGrams directData pair0405 700 = true := by
  apply row_decoded_column integerGrams directData pair0405 pair0700
    700 pair_query0700.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0405 pair0700
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0405 pair0700
      6 24 11 29 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0405.permutations pair_query0700.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0405 pair0700
        405 700 166 3 3 5 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0405 pair_query0700
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 29 24
        72 2 26 12 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0413 ordered_query1967
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0740 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 29 11 24
        238 3 5 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0431 ordered_query0761
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 11 29 6
        238 3 9 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1619 ordered_query1949
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 29 11 6
        72 2 3 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1637 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0107 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0405_0913 :
    rowColumnCheck integerGrams directData pair0405 913 = true := by
  apply row_decoded_column integerGrams directData pair0405 pair0913
    913 pair_query0913.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0405 pair0913
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0405 pair0913
      6 24 15 28 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0405.permutations pair_query0913.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0405 pair0913
        405 913 166 3 3 6 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0405 pair_query0913
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 28 24
        76 2 22 12 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0417 ordered_query1900
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0628 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 28 15 24
        234 3 6 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0430 ordered_query1029
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 15 28 6
        234 3 9 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1623 ordered_query1882
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 28 15 6
        76 2 3 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1636 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0111 (by decide +kernel))
  · exact scalar056_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0405_1117 :
    rowColumnCheck integerGrams directData pair0405 1117 = true := by
  apply row_decoded_column integerGrams directData pair0405 pair1117
    1117 pair_query1117.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0405 pair1117
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0405 pair1117
      6 24 19 34 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0405.permutations pair_query1117.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0405 pair1117
        405 1117 166 3 3 7 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0405 pair_query1117
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 19 34 24
        14 3 3 17 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0421 ordered_query2302
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 19 24
        168 2 2 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0436 ordered_query1297
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 19 34 6
        168 2 22 11 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1627 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0627 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 34 19 6
        14 3 14 10 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1642 ordered_query1279
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_0405_1163 :
    rowColumnCheck integerGrams directData pair0405 1163 = true := by
  apply row_decoded_column integerGrams directData pair0405 pair1163
    1163 pair_query1163.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0405 pair1163
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0405 pair1163
      6 24 20 33 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0405.permutations pair_query1163.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0405 pair1163
        405 1163 166 3 3 8 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0405 pair_query1163
        holo_map166 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 33 24
        138 2 2 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0422 ordered_query2235
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 33 20 24
        44 3 3 17 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0435 ordered_query1364
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 20 33 6
        44 3 14 10 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1628 ordered_query2217
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 24 33 20 6
        138 2 22 11 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1641 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0627 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0406_0027 :
    rowColumnCheck integerGrams directData pair0406 27 = true := by
  apply row_decoded_column integerGrams directData pair0406 pair0027
    27 pair_query0027.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair0027
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0406 pair0027
      6 25 0 27 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0406.permutations pair_query0027.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0406 pair0027
        406 27 38 2 3 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0406 pair_query0027
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 27 25
        140 2 17 12 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0402 ordered_query1834
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0488 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 0 25
        170 2 2 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0429 ordered_query0025
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 0 27 6
        170 2 17 11 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1675 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 27 0 6
        140 2 3 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1702 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0084 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0406_0281 :
    rowColumnCheck integerGrams directData pair0406 281 = true := by
  apply row_decoded_column integerGrams directData pair0406 pair0281
    281 pair_query0281.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair0281
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0406 pair0281
      6 25 4 23 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0406.permutations pair_query0281.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0406 pair0281
        406 281 38 2 3 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0406 pair_query0281
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 23 25
        136 1 11 5 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query1566
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 23 4 25
        174 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0425 ordered_query0293
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 4 23 6
        174 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1679 ordered_query1547
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 23 4 6
        136 1 15 1 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1698 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0601 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0406_0344 :
    rowColumnCheck integerGrams directData pair0406 344 = true := by
  apply row_decoded_column integerGrams directData pair0406 pair0344
    344 pair_query0344.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair0344
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0406 pair0344
      6 25 5 24 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0406.permutations pair_query0344.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0406 pair0344
        406 344 38 2 3 2 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0406 pair_query0344
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 24 25
        128 1 21 35 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0407 ordered_query1633
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0875 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 24 5 25
        166 3 3 4 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0426 ordered_query0360
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 5 24 6
        166 3 9 10 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1680 ordered_query1614
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 24 5 6
        128 1 25 31 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1699 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1031 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0406_0406 :
    rowColumnCheck integerGrams directData pair0406 406 = true := by
  apply row_decoded_column integerGrams directData pair0406 pair0406
    406 pair_query0406.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair0406
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0406 pair0406
      6 25 6 25 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0406.permutations pair_query0406.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0406 pair0406
        406 406 38 2 3 3 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0406 pair_query0406
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 25 25
        0 0 6 25 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query1700
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0427 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 6 25
        38 2 3 3 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query0427 ordered_query0427
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 6 25 6
        38 2 12 12 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1681 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 25 6 6
        0 0 25 6 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1700 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1681 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0406_0467 :
    rowColumnCheck integerGrams directData pair0406 467 = true := by
  apply row_decoded_column integerGrams directData pair0406 pair0467
    467 pair_query0467.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair0467
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0406 pair0467
      6 25 7 26 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0406.permutations pair_query0467.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0406 pair0467
        406 467 38 2 3 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0406 pair_query0467
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 26 25
        8 1 21 35 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0409 ordered_query1767
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0875 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 26 7 25
        46 3 3 4 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0428 ordered_query0494
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 7 26 6
        46 3 9 10 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1682 ordered_query1748
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 26 7 6
        8 1 25 31 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1701 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1031 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0406_0529 :
    rowColumnCheck integerGrams directData pair0406 529 = true := by
  apply row_decoded_column integerGrams directData pair0406 pair0529
    529 pair_query0529.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair0529
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0406 pair0529
      6 25 8 29 0
      0 0 0 0
      pair_query0406.permutations pair_query0529.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0406 pair0529
        406 529 38 2 3 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0406 pair_query0529
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 29 25
        200 2 25 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0410 ordered_query1968
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0712 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 29 8 25
        238 3 5 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0431 ordered_query0561
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 8 29 6
        238 3 8 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1683 ordered_query1949
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 29 8 6
        200 2 3 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1704 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0104 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0406_0754 :
    rowColumnCheck integerGrams directData pair0406 754 = true := by
  apply row_decoded_column integerGrams directData pair0406 pair0754
    754 pair_query0754.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair0754
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0406 pair0754
      6 25 12 28 0
      0 0 0 0
      pair_query0406.permutations pair_query0754.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0406 pair0754
        406 754 38 2 3 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0406 pair_query0754
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 28 25
        204 2 21 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0414 ordered_query1901
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0600 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 28 12 25
        234 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0430 ordered_query0829
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 12 28 6
        234 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1687 ordered_query1882
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 28 12 6
        204 2 3 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1703 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0108 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0406_0970 :
    rowColumnCheck integerGrams directData pair0406 970 = true := by
  apply row_decoded_column integerGrams directData pair0406 pair0970
    970 pair_query0970.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair0970
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0406 pair0970
      6 25 16 34 0
      0 0 0 0
      pair_query0406.permutations pair_query0970.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0406 pair0970
        406 970 38 2 3 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0406 pair_query0970
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 16 34 25
        142 3 2 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0418 ordered_query2303
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 16 25
        168 2 2 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0436 ordered_query1097
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 16 34 6
        168 2 21 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1691 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 34 16 6
        142 3 14 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1709 ordered_query1078
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0406_1160 :
    rowColumnCheck integerGrams directData pair0406 1160 = true := by
  apply row_decoded_column integerGrams directData pair0406 pair1160
    1160 pair_query1160.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair1160
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0406 pair1160
      6 25 20 30 0
      0 0 0 0
      pair_query0406.permutations pair_query1160.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0406 pair1160
        406 1160 38 2 3 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0406 pair_query1160
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 30 25
        138 2 2 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0422 ordered_query2035
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 30 20 25
        172 3 2 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0432 ordered_query1365
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 20 30 6
        172 3 14 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1695 ordered_query2016
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 30 20 6
        138 2 21 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1705 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0599 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0406_1212 :
    rowColumnCheck integerGrams directData pair0406 1212 = true := by
  apply row_decoded_column integerGrams directData pair0406 pair1212
    1212 pair_query1212.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair1212
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0406 pair1212
      6 25 21 36 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0406.permutations pair_query1212.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0406 pair1212
        406 1212 38 2 3 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0406 pair_query1212
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 21 36 25
        202 3 6 17 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0423 ordered_query2437
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 36 21 25
        236 3 5 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0438 ordered_query1432
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 21 36 6
        236 3 14 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1696 ordered_query2418
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 36 21 6
        202 3 14 12 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1711 ordered_query1413
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0264 (by decide +kernel))
  · exact scalar063_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0406_1256 :
    rowColumnCheck integerGrams directData pair0406 1256 = true := by
  apply row_decoded_column integerGrams directData pair0406 pair1256
    1256 pair_query1256.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair1256
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0406 pair1256
      6 25 22 35 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0406.permutations pair_query1256.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0406 pair1256
        406 1256 38 2 3 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0406 pair_query1256
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 22 35 25
        206 3 5 17 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0424 ordered_query2370
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 35 22 25
        232 3 6 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0437 ordered_query1499
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 22 35 6
        232 3 14 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1697 ordered_query2351
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 35 22 6
        206 3 14 13 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1710 ordered_query1480
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0406_1931 :
    rowColumnCheck integerGrams directData pair0406 1931 = true := by
  apply row_decoded_column integerGrams directData pair0406 pair1931
    1931 pair_query1931.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair1931
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0406 pair1931
      6 25 41 45 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0406.permutations pair_query1931.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0406 pair1931
        406 1931 38 2 3 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0406 pair_query1931
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 45 25
        137 2 2 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0443 ordered_query3040
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 45 41 25
        175 4 0 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0447 ordered_query2772
        mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 41 45 6
        175 4 1 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1716 ordered_query3021
        mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 45 41 6
        137 2 6 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1720 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0179 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0406_2146 :
    rowColumnCheck integerGrams directData pair0406 2146 = true := by
  apply row_decoded_column integerGrams directData pair0406 pair2146
    2146 pair_query2146.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair2146
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0406 pair2146
      6 25 51 55 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0406.permutations pair_query2146.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0406 pair2146
        406 2146 38 2 3 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0406 pair_query2146
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 55 25
        153 2 2 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0453 ordered_query3710
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 55 51 25
        191 4 0 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0457 ordered_query3442
        mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 51 55 6
        191 4 1 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1726 ordered_query3691
        mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 55 51 6
        153 2 6 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1730 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0179 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0406_2261 :
    rowColumnCheck integerGrams directData pair0406 2261 = true := by
  apply row_decoded_column integerGrams directData pair0406 pair2261
    2261 pair_query2261.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0406 pair2261
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0406 pair2261
      6 25 61 65 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0406.permutations pair_query2261.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0406 pair2261
        406 2261 38 2 3 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0406 pair_query2261
        holo_map038 holo_dim2 holo_nums2
        entry_holo2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 61 65 25
        152 2 2 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0463 ordered_query4380
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 65 61 25
        190 4 0 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0467 ordered_query4112
        mixed_map190 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 61 65 6
        190 4 1 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1736 ordered_query4361
        mixed_map190 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 25 65 61 6
        152 2 6 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1740 ordered_query4093
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0179 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0407_0093 :
    rowColumnCheck integerGrams directData pair0407 93 = true := by
  apply row_decoded_column integerGrams directData pair0407 pair0093
    93 pair_query0093.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0407 pair0093
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0407 pair0093
      6 26 1 27 0
      0 0 0 0
      pair_query0407.permutations pair_query0093.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0407 pair0093
        407 93 46 3 3 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0407 pair_query0093
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 27 26
        132 2 18 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0403 ordered_query1835
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0516 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 1 26
        170 2 2 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0429 ordered_query0093
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 1 27 6
        170 2 19 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1743 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0543 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 27 1 6
        132 2 3 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1769 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0093 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0407_0282 :
    rowColumnCheck integerGrams directData pair0407 282 = true := by
  apply row_decoded_column integerGrams directData pair0407 pair0282
    282 pair_query0282.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0407 pair0282
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0407 pair0282
      6 26 4 24 0
      0 0 0 0
      pair_query0407.permutations pair_query0282.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0407 pair0282
        407 282 46 3 3 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0407 pair_query0282
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 24 26
        136 1 11 25 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query1634
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0465 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 24 4 26
        166 3 3 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0426 ordered_query0294
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 4 24 6
        166 3 8 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1746 ordered_query1614
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 24 4 6
        136 1 35 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query1766 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1401 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0407_0343 :
    rowColumnCheck integerGrams directData pair0407 343 = true := by
  apply row_decoded_column integerGrams directData pair0407 pair0343
    343 pair_query0343.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0407 pair0343
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0407 pair0343
      6 26 5 23 0
      0 0 0 0
      pair_query0407.permutations pair_query0343.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0407 pair0343
        407 343 46 3 3 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0407 pair_query0343
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 23 26
        128 1 21 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query1567
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0845 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 23 5 26
        174 3 2 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0425 ordered_query0361
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 5 23 6
        174 3 10 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1747 ordered_query1547
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 23 5 6
        128 1 15 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1765 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0631 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0407_0407 :
    rowColumnCheck integerGrams directData pair0407 407 = true := by
  apply row_decoded_column integerGrams directData pair0407 pair0407
    407 pair_query0407.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0407 pair0407
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0407 pair0407
      6 26 6 26 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0407.permutations pair_query0407.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0407 pair0407
        407 407 46 3 3 3 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0407 pair_query0407
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 26 26
        0 0 6 26 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query1768
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0428 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 26 6 26
        46 3 3 3 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0428 ordered_query0428
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 6 26 6
        46 3 10 10 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1748 ordered_query1748
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 26 6 6
        0 0 26 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1768 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1748 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0407_0466 :
    rowColumnCheck integerGrams directData pair0407 466 = true := by
  apply row_decoded_column integerGrams directData pair0407 pair0466
    466 pair_query0466.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0407 pair0466
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0407 pair0466
      6 26 7 25 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0407.permutations pair_query0466.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0407 pair0466
        407 466 46 3 3 4 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0407 pair_query0466
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 25 26
        8 1 21 25 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query1701
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0865 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 7 26
        38 2 3 4 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0427 ordered_query0495
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 7 25 6
        38 2 13 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1749 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0376 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 25 7 6
        8 1 35 31 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1767 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1431 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0407_0587 :
    rowColumnCheck integerGrams directData pair0407 587 = true := by
  apply row_decoded_column integerGrams directData pair0407 pair0587
    587 pair_query0587.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0407 pair0587
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0407 pair0587
      6 26 9 29 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0407.permutations pair_query0587.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0407 pair0587
        407 587 46 3 3 5 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0407 pair_query0587
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 29 26
        192 2 26 12 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0411 ordered_query1969
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0740 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 29 9 26
        238 3 5 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0431 ordered_query0629
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 9 29 6
        238 3 10 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1751 ordered_query1949
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 29 9 6
        192 2 3 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1771 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0107 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0407_0808 :
    rowColumnCheck integerGrams directData pair0407 808 = true := by
  apply row_decoded_column integerGrams directData pair0407 pair0808
    808 pair_query0808.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0407 pair0808
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0407 pair0808
      6 26 13 28 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0407.permutations pair_query0808.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0407 pair0808
        407 808 46 3 3 6 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0407 pair_query0808
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 28 26
        196 2 22 12 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0415 ordered_query1902
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0628 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 28 13 26
        234 3 6 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0430 ordered_query0897
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 13 28 6
        234 3 10 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1755 ordered_query1882
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 28 13 6
        196 2 3 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1770 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0111 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0407_1020 :
    rowColumnCheck integerGrams directData pair0407 1020 = true := by
  apply row_decoded_column integerGrams directData pair0407 pair1020
    1020 pair_query1020.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0407 pair1020
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0407 pair1020
      6 26 17 34 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query0407.permutations pair_query1020.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0407 pair1020
        407 1020 46 3 3 7 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0407 pair_query1020
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 17 34 26
        134 3 3 17 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0419 ordered_query2304
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 17 26
        168 2 2 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0436 ordered_query1165
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 17 34 6
        168 2 23 11 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1759 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0655 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 34 17 6
        134 3 14 10 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1776 ordered_query1145
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
  · exact scalar056_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0407_1161 :
    rowColumnCheck integerGrams directData pair0407 1161 = true := by
  apply row_decoded_column integerGrams directData pair0407 pair1161
    1161 pair_query1161.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0407 pair1161
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0407 pair1161
      6 26 20 31 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0407.permutations pair_query1161.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0407 pair1161
        407 1161 46 3 3 8 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0407 pair_query1161
        holo_map046 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 31 26
        138 2 2 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0422 ordered_query2103
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 31 20 26
        164 3 3 17 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0433 ordered_query1366
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 20 31 6
        164 3 14 10 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1762 ordered_query2083
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 26 31 20 6
        138 2 23 11 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1773 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0655 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0408_0025 :
    rowColumnCheck integerGrams directData pair0408 25 = true := by
  apply row_decoded_column integerGrams directData pair0408 pair0025
    25 pair_query0025.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair0025
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0408 pair0025
      6 27 0 25 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0408.permutations pair_query0025.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0408 pair0025
        408 25 170 2 2 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0408 pair_query0025
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 25 27
        140 2 17 3 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0402 ordered_query1702
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 0 27
        38 2 3 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0427 ordered_query0027
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 0 25 6
        38 2 17 12 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query1809 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0488 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 25 0 6
        140 2 12 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query1834 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0336 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0408_0092 :
    rowColumnCheck integerGrams directData pair0408 92 = true := by
  apply row_decoded_column integerGrams directData pair0408 pair0092
    92 pair_query0092.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair0092
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0408 pair0092
      6 27 1 26 0
      0 0 0 0
      pair_query0408.permutations pair_query0092.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0408 pair0092
        408 92 170 2 2 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0408 pair_query0092
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 26 27
        132 2 18 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0403 ordered_query1769
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0507 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 26 1 27
        46 3 3 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0428 ordered_query0094
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 1 26 6
        46 3 11 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1810 ordered_query1748
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 26 1 6
        132 2 12 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1835 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0345 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0408_0154 :
    rowColumnCheck integerGrams directData pair0408 154 = true := by
  apply row_decoded_column integerGrams directData pair0408 pair0154
    154 pair_query0154.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair0154
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0408 pair0154
      6 27 2 23 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0408.permutations pair_query0154.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0408 pair0154
        408 154 170 2 2 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0408 pair_query0154
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 23 27
        4 1 12 5 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query1568
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0485 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 23 2 27
        174 3 2 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0425 ordered_query0161
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 2 23 6
        174 3 11 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query1811 ordered_query1547
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 23 2 6
        4 1 15 2 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query1832 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0602 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0408_0219 :
    rowColumnCheck integerGrams directData pair0408 219 = true := by
  apply row_decoded_column integerGrams directData pair0408 pair0219
    219 pair_query0219.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair0219
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0408 pair0219
      6 27 3 24 0
      0 0 0 0
      pair_query0408.permutations pair_query0219.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0408 pair0219
        408 219 170 2 2 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0408 pair_query0219
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 24 27
        12 2 18 3 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0405 ordered_query1635
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0507 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 24 3 27
        166 3 3 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0426 ordered_query0228
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 3 24 6
        166 3 11 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1812 ordered_query1614
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 24 3 6
        12 2 12 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1833 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0345 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0408_0408 :
    rowColumnCheck integerGrams directData pair0408 408 = true := by
  apply row_decoded_column integerGrams directData pair0408 pair0408
    408 pair_query0408.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair0408
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0408 pair0408
      6 27 6 27 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0408.permutations pair_query0408.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0408 pair0408
        408 408 170 2 2 2 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0408 pair_query0408
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 27 27
        0 0 6 27 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query1836
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0429 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 6 27
        170 2 2 2 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query0429 ordered_query0429
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 6 27 6
        170 2 11 11 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query1815 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 27 6 6
        0 0 27 6 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query1836 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1815 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0408_0643 :
    rowColumnCheck integerGrams directData pair0408 643 = true := by
  apply row_decoded_column integerGrams directData pair0408 pair0643
    643 pair_query0643.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair0643
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0408 pair0643
      6 27 10 28 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0408.permutations pair_query0643.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0408 pair0643
        408 643 170 2 2 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0408 pair_query0643
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 28 27
        64 1 32 25 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0412 ordered_query1903
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1305 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 28 10 27
        234 3 6 5 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0430 ordered_query0697
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 10 28 6
        234 3 13 12 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1819 ordered_query1882
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 28 10 6
        64 1 35 22 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1837 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1422 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0408_0862 :
    rowColumnCheck integerGrams directData pair0408 862 = true := by
  apply row_decoded_column integerGrams directData pair0408 pair0862
    862 pair_query0862.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair0862
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0408 pair0862
      6 27 14 29 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0408.permutations pair_query0862.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0408 pair0862
        408 862 170 2 2 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0408 pair_query0862
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 29 27
        68 1 22 35 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0416 ordered_query1970
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0915 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 29 14 27
        238 3 5 6 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0431 ordered_query0965
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 14 29 6
        238 3 12 13 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query1823 ordered_query1949
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 29 14 6
        68 1 25 32 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query1838 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1032 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0408_0968 :
    rowColumnCheck integerGrams directData pair0408 968 = true := by
  apply row_decoded_column integerGrams directData pair0408 pair0968
    968 pair_query0968.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair0968
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0408 pair0968
      6 27 16 32 0
      0 0 0 0
      pair_query0408.permutations pair_query0968.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0408 pair0968
        408 968 170 2 2 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0408 pair_query0968
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 16 32 27
        142 3 2 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0418 ordered_query2171
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 16 27
        36 2 3 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0434 ordered_query1099
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 16 32 6
        36 2 21 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query1825 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0600 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 32 16 6
        142 3 15 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1841 ordered_query1078
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0277 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0408_1019 :
    rowColumnCheck integerGrams directData pair0408 1019 = true := by
  apply row_decoded_column integerGrams directData pair0408 pair1019
    1019 pair_query1019.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair1019
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0408 pair1019
      6 27 17 33 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0408.permutations pair_query1019.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0408 pair1019
        408 1019 170 2 2 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0408 pair_query1019
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 17 33 27
        134 3 3 16 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0419 ordered_query2238
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 33 17 27
        44 3 3 16 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0435 ordered_query1166
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 17 33 6
        44 3 15 10 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1826 ordered_query2217
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 33 17 6
        134 3 15 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query1842 ordered_query1145
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0408_1065 :
    rowColumnCheck integerGrams directData pair0408 1065 = true := by
  apply row_decoded_column integerGrams directData pair0408 pair1065
    1065 pair_query1065.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair1065
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0408 pair1065
      6 27 18 30 0
      0 0 0 0
      pair_query0408.permutations pair_query1065.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0408 pair1065
        408 1065 170 2 2 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0408 pair_query1065
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 30 27
        6 2 3 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0420 ordered_query2037
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 30 18 27
        172 3 2 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0432 ordered_query1233
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 18 30 6
        172 3 15 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query1827 ordered_query2016
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 30 18 6
        6 2 21 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1839 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0600 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0408_1114 :
    rowColumnCheck integerGrams directData pair0408 1114 = true := by
  apply row_decoded_column integerGrams directData pair0408 pair1114
    1114 pair_query1114.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair1114
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0408 pair1114
      6 27 19 31 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0408.permutations pair_query1114.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0408 pair1114
        408 1114 170 2 2 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0408 pair_query1114
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 19 31 27
        14 3 3 16 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0421 ordered_query2104
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 31 19 27
        164 3 3 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0433 ordered_query1300
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 19 31 6
        164 3 15 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1828 ordered_query2083
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 31 19 6
        14 3 15 10 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query1840 ordered_query1279
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
  · exact scalar063_01

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0408_1878 :
    rowColumnCheck integerGrams directData pair0408 1878 = true := by
  apply row_decoded_column integerGrams directData pair0408 pair1878
    1878 pair_query1878.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair1878
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0408 pair1878
      6 27 39 45 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0408.permutations pair_query1878.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0408 pair1878
        408 1878 170 2 2 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0408 pair_query1878
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 45 27
        5 2 3 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0441 ordered_query3042
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 45 39 27
        175 4 0 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0447 ordered_query2640
        mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 39 45 6
        175 4 2 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1848 ordered_query3021
        mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 45 39 6
        5 2 6 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1854 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0180 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0408_2113 :
    rowColumnCheck integerGrams directData pair0408 2113 = true := by
  apply row_decoded_column integerGrams directData pair0408 pair2113
    2113 pair_query2113.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair2113
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0408 pair2113
      6 27 49 55 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0408.permutations pair_query2113.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0408 pair2113
        408 2113 170 2 2 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0408 pair_query2113
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 55 27
        21 2 3 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0451 ordered_query3712
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 55 49 27
        191 4 0 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0457 ordered_query3310
        mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 49 55 6
        191 4 2 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1858 ordered_query3691
        mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 55 49 6
        21 2 6 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1864 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0180 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0408_2248 :
    rowColumnCheck integerGrams directData pair0408 2248 = true := by
  apply row_decoded_column integerGrams directData pair0408 pair2248
    2248 pair_query2248.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0408 pair2248
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0408 pair2248
      6 27 59 65 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0408.permutations pair_query2248.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0408 pair2248
        408 2248 170 2 2 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0408 pair_query2248
        holo_map170 holo_dim2 holo_nums2
        entry_holo2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 65 27
        20 2 3 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0461 ordered_query4382
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 65 59 27
        190 4 0 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0467 ordered_query3980
        mixed_map190 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 59 65 6
        190 4 2 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query1868 ordered_query4361
        mixed_map190 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 27 65 59 6
        20 2 6 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query1874 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0180 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0409_0160 :
    rowColumnCheck integerGrams directData pair0409 160 = true := by
  apply row_decoded_column integerGrams directData pair0409 pair0160
    160 pair_query0160.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0409 pair0160
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0409 pair0160
      6 28 2 29 0
      0 0 0 0
      pair_query0409.permutations pair_query0160.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0409 pair0160
        409 160 234 3 6 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0409 pair_query0160
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 29 28
        4 1 12 35 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query1971
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 29 2 28
        238 3 5 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0431 ordered_query0162
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 2 29 6
        238 3 11 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1878 ordered_query1949
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 29 2 6
        4 1 25 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1905 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1002 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0409_0409 :
    rowColumnCheck integerGrams directData pair0409 409 = true := by
  apply row_decoded_column integerGrams directData pair0409 pair0409
    409 pair_query0409.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0409 pair0409
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0409 pair0409
      6 28 6 28 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0409.permutations pair_query0409.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0409 pair0409
        409 409 234 3 6 6 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0409 pair_query0409
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 28 28
        0 0 6 28 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query1904
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0430 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 28 6 28
        234 3 6 6 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0430 ordered_query0430
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 6 28 6
        234 3 12 12 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1882 ordered_query1882
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 28 6 6
        0 0 28 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1904 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1882 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0409_0642 :
    rowColumnCheck integerGrams directData pair0409 642 = true := by
  apply row_decoded_column integerGrams directData pair0409 pair0642
    642 pair_query0642.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0409 pair0642
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0409 pair0642
      6 28 10 27 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0409.permutations pair_query0642.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0409 pair0642
        409 642 234 3 6 5 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0409 pair_query0642
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 27 28
        64 1 32 35 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query1837
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1315 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 10 28
        170 2 2 3 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0429 ordered_query0698
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 10 27 6
        170 2 12 11 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1886 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 27 10 6
        64 1 25 22 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1903 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1022 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0409_0751 :
    rowColumnCheck integerGrams directData pair0409 751 = true := by
  apply row_decoded_column integerGrams directData pair0409 pair0751
    751 pair_query0751.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0409 pair0751
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0409 pair0751
      6 28 12 25 0
      0 0 0 0
      pair_query0409.permutations pair_query0751.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0409 pair0751
        409 751 234 3 6 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0409 pair_query0751
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 25 28
        204 2 21 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0414 ordered_query1703
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0591 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 12 28
        38 2 3 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0427 ordered_query0832
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 12 25 6
        38 2 18 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1888 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0516 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 25 12 6
        204 2 12 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1901 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0360 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0409_0806 :
    rowColumnCheck integerGrams directData pair0409 806 = true := by
  apply row_decoded_column integerGrams directData pair0409 pair0806
    806 pair_query0806.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0409 pair0806
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0409 pair0806
      6 28 13 26 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0409.permutations pair_query0806.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0409 pair0806
        409 806 234 3 6 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0409 pair_query0806
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 26 28
        196 2 22 3 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0415 ordered_query1770
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0619 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 26 13 28
        46 3 3 6 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0428 ordered_query0899
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 13 26 6
        46 3 12 10 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1889 ordered_query1748
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 26 13 6
        196 2 12 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1902 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0363 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0409_0856 :
    rowColumnCheck integerGrams directData pair0409 856 = true := by
  apply row_decoded_column integerGrams directData pair0409 pair0856
    856 pair_query0856.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0409 pair0856
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0409 pair0856
      6 28 14 23 0
      0 0 0 0
      pair_query0409.permutations pair_query0856.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0409 pair0856
        409 856 234 3 6 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0409 pair_query0856
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 23 28
        68 1 22 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query1569
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0885 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 23 14 28
        174 3 2 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0425 ordered_query0966
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 14 23 6
        174 3 12 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1890 ordered_query1547
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 23 14 6
        68 1 15 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1899 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0632 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0409_0909 :
    rowColumnCheck integerGrams directData pair0409 909 = true := by
  apply row_decoded_column integerGrams directData pair0409 pair0909
    909 pair_query0909.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0409 pair0909
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0409 pair0909
      6 28 15 24 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0409.permutations pair_query0909.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0409 pair0909
        409 909 234 3 6 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0409 pair_query0909
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 24 28
        76 2 22 3 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0417 ordered_query1636
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0619 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 24 15 28
        166 3 3 6 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0426 ordered_query1033
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 15 24 6
        166 3 12 10 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1891 ordered_query1614
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 24 15 6
        76 2 12 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1900 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0363 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0409_1071 :
    rowColumnCheck integerGrams directData pair0409 1071 = true := by
  apply row_decoded_column integerGrams directData pair0409 pair1071
    1071 pair_query1071.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0409 pair1071
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0409 pair1071
      6 28 18 36 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0409.permutations pair_query1071.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0409 pair1071
        409 1071 234 3 6 7 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0409 pair_query1071
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 36 28
        6 2 3 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0420 ordered_query2440
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 36 18 28
        236 3 5 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0438 ordered_query1234
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 18 36 6
        236 3 15 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1894 ordered_query2418
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 36 18 6
        6 2 22 12 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1912 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0628 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0409_1253 :
    rowColumnCheck integerGrams directData pair0409 1253 = true := by
  apply row_decoded_column integerGrams directData pair0409 pair1253
    1253 pair_query1253.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0409 pair1253
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0409 pair1253
      6 28 22 32 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query0409.permutations pair_query1253.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0409 pair1253
        409 1253 234 3 6 8 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0409 pair_query1253
        holo_map234 holo_dim3 holo_nums3
        entry_holo3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 22 32 28
        206 3 5 16 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0424 ordered_query2172
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 22 28
        36 2 3 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0434 ordered_query1502
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 22 32 6
        36 2 22 12 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1898 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0628 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 28 32 22 6
        206 3 15 13 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1908 ordered_query1480
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0283 (by decide +kernel))
  · exact scalar056_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
