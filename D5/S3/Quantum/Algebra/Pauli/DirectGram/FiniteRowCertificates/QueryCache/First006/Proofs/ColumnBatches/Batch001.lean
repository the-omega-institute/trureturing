/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/ColumnBatches/Batch001
   generality: I
   mirror-B: none(waiver:Internal exact coefficient proofs consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First006/Proofs/ColumnBatches/Batch001.coefficient_0410_0159
   digest: Exact coefficient proofs for the unchanged complex four-qubit degree-two moment bound, grouped to reuse compiler inputs. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Entries063Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Entries006Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First006.Ordered006Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First007.Ordered007Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Ordered008Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First009.Ordered009Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First010.Ordered010Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Ordered011Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Entries012Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First012.Ordered012Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Entries013Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Ordered013Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Entries014Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First014.Ordered014Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First015.Entries015Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First020.Pairs020Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First023.Ordered023Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Entries024Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First024.Ordered024Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Entries025Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First025.Ordered025Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First026.Ordered026Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.MapsAndSupport027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Ordered027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First027.Pairs027Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First028.Ordered028Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Entries029Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First029.Ordered029Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Entries030Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First030.Ordered030Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Entries031Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First031.Ordered031Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First032.Entries032Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.Pairs034Part00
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Ordered040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.Pairs040Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.MapsAndSupport041
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Ordered041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First041.Pairs041Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.MapsAndSupport042
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Ordered042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First042.Pairs042Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.MapsAndSupport043
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Ordered043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First043.Pairs043Part05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.Ordered044Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.Ordered045Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.Ordered046Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First047.Ordered047Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Entries048Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First048.Ordered048Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First049.Entries049Part03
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Entries052Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.MapsAndSupport052
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Ordered052Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Pairs052Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First052.Pairs052Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Entries055Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.Ordered055Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Entries056Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Ordered056Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.Scalars056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First057.Ordered057Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Entries058Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First058.Ordered058Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.MapsAndSupport061
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Ordered061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First061.Pairs061Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First062.Entries062Part01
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Ordered065Part03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars063
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.Scalars065

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0410_0159 :
    rowColumnCheck integerGrams directData pair0410 159 = true := by
  apply row_decoded_column integerGrams directData pair0410 pair0159
    159 pair_query0159.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0410 pair0159
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0410 pair0159
      6 29 2 28 0
      0 0 0 0
      pair_query0410.permutations pair_query0159.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0410 pair0159
        410 159 238 3 5 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0410 pair_query0159
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 28 29
        4 1 12 25 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query1905
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0505 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 28 2 29
        234 3 6 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0430 ordered_query0163
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 2 28 6
        234 3 11 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query1945 ordered_query1882
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 28 2 6
        4 1 35 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query1971 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1402 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0410_0410 :
    rowColumnCheck integerGrams directData pair0410 410 = true := by
  apply row_decoded_column integerGrams directData pair0410 pair0410
    410 pair_query0410.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0410 pair0410
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0410 pair0410
      6 29 6 29 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0410.permutations pair_query0410.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0410 pair0410
        410 410 238 3 5 5 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0410 pair_query0410
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 29 29
        0 0 6 29 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query1972
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0431 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 29 6 29
        238 3 5 5 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0431 ordered_query0431
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 6 29 6
        238 3 13 13 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query1949 ordered_query1949
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 29 6 6
        0 0 29 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query1972 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_1949 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0410_0525 :
    rowColumnCheck integerGrams directData pair0410 525 = true := by
  apply row_decoded_column integerGrams directData pair0410 pair0525
    525 pair_query0525.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0410 pair0525
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0410 pair0525
      6 29 8 25 0
      0 0 0 0
      pair_query0410.permutations pair_query0525.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0410 pair0525
        410 525 238 3 5 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0410 pair_query0525
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 25 29
        200 2 25 3 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0410 ordered_query1704
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0703 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 8 29
        38 2 3 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0427 ordered_query0565
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 8 25 6
        38 2 19 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query1951 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0544 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 25 8 6
        200 2 12 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query1968 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0356 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0410_0584 :
    rowColumnCheck integerGrams directData pair0410 584 = true := by
  apply row_decoded_column integerGrams directData pair0410 pair0584
    584 pair_query0584.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0410 pair0584
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0410 pair0584
      6 29 9 26 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0410.permutations pair_query0584.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0410 pair0584
        410 584 238 3 5 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0410 pair_query0584
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 26 29
        192 2 26 3 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0411 ordered_query1771
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 26 9 29
        46 3 3 5 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0428 ordered_query0632
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 9 26 6
        46 3 13 10 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1952 ordered_query1748
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 26 9 6
        192 2 12 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1969 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0410_0638 :
    rowColumnCheck integerGrams directData pair0410 638 = true := by
  apply row_decoded_column integerGrams directData pair0410 pair0638
    638 pair_query0638.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0410 pair0638
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0410 pair0638
      6 29 10 23 0
      0 0 0 0
      pair_query0410.permutations pair_query0638.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0410 pair0638
        410 638 238 3 5 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0410 pair_query0638
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 23 29
        64 1 32 5 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query1570
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1285 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 23 10 29
        174 3 2 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0425 ordered_query0699
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 10 23 6
        174 3 13 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query1953 ordered_query1547
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 23 10 6
        64 1 15 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query1966 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0622 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0410_0695 :
    rowColumnCheck integerGrams directData pair0410 695 = true := by
  apply row_decoded_column integerGrams directData pair0410 pair0695
    695 pair_query0695.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0410 pair0695
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0410 pair0695
      6 29 11 24 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0410.permutations pair_query0695.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0410 pair0695
        410 695 238 3 5 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0410 pair_query0695
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 24 29
        72 2 26 3 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0413 ordered_query1637
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0731 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 24 11 29
        166 3 3 5 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0426 ordered_query0766
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 11 24 6
        166 3 13 10 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1954 ordered_query1614
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 24 11 6
        72 2 12 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1967 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0359 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0410_0860 :
    rowColumnCheck integerGrams directData pair0410 860 = true := by
  apply row_decoded_column integerGrams directData pair0410 pair0860
    860 pair_query0860.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0410 pair0860
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0410 pair0860
      6 29 14 27 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0410.permutations pair_query0860.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0410 pair0860
        410 860 238 3 5 6 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0410 pair_query0860
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 27 29
        68 1 22 25 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query1838
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0905 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 14 29
        170 2 2 4 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0429 ordered_query0967
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 14 27 6
        170 2 13 11 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query1957 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 27 14 6
        68 1 35 32 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query1970 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1432 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0410_1070 :
    rowColumnCheck integerGrams directData pair0410 1070 = true := by
  apply row_decoded_column integerGrams directData pair0410 pair1070
    1070 pair_query1070.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0410 pair1070
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0410 pair1070
      6 29 18 35 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0410.permutations pair_query1070.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0410 pair1070
        410 1070 238 3 5 7 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0410 pair_query1070
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 35 29
        6 2 3 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0420 ordered_query2374
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 35 18 29
        232 3 6 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0437 ordered_query1235
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 18 35 6
        232 3 15 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query1961 ordered_query2351
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 35 18 6
        6 2 23 12 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query1978 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0656 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0410_1208 :
    rowColumnCheck integerGrams directData pair0410 1208 = true := by
  apply row_decoded_column integerGrams directData pair0410 pair1208
    1208 pair_query1208.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0410 pair1208
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0410 pair1208
      6 29 21 32 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0410.permutations pair_query1208.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0410 pair1208
        410 1208 238 3 5 8 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0410 pair_query1208
        holo_map238 holo_dim3 holo_nums3
        entry_holo3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 21 32 29
        202 3 6 16 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0423 ordered_query2173
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 21 29
        36 2 3 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0434 ordered_query1436
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 21 32 6
        36 2 23 12 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query1964 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0656 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 29 32 21 6
        202 3 15 12 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query1975 ordered_query1413
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_0411_0165 :
    rowColumnCheck integerGrams directData pair0411 165 = true := by
  apply row_decoded_column integerGrams directData pair0411 pair0165
    165 pair_query0165.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair0165
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0411 pair0165
      6 30 2 34 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0411.permutations pair_query0165.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0411 pair0165
        411 165 172 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0411 pair_query0165
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 34 30
        4 1 12 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0404 ordered_query2308
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0496 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 2 30
        168 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0436 ordered_query0164
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 2 34 6
        168 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2012 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 34 2 6
        4 1 6 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2044 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0242 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0411_0290 :
    rowColumnCheck integerGrams directData pair0411 290 = true := by
  apply row_decoded_column integerGrams directData pair0411 pair0290
    290 pair_query0290.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair0290
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0411 pair0290
      6 30 4 32 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0411.permutations pair_query0290.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0411 pair0290
        411 290 172 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0411 pair_query0290
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 32 30
        136 1 11 16 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0406 ordered_query2174
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0456 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 4 30
        36 2 3 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0434 ordered_query0298
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 4 32 6
        36 2 10 12 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2014 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 32 4 6
        136 1 6 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2042 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0241 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0411_0353 :
    rowColumnCheck integerGrams directData pair0411 353 = true := by
  apply row_decoded_column integerGrams directData pair0411 pair0353
    353 pair_query0353.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair0353
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0411 pair0353
      6 30 5 33 0
      0 0 0 0
      pair_query0411.permutations pair_query0353.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0411 pair0353
        411 353 172 3 2 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0411 pair_query0353
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 33 30
        128 1 21 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query2241
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0856 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 33 5 30
        44 3 3 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0435 ordered_query0365
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 5 33 6
        44 3 7 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2015 ordered_query2217
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 33 5 6
        128 1 6 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2043 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0271 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0411_0411 :
    rowColumnCheck integerGrams directData pair0411 411 = true := by
  apply row_decoded_column integerGrams directData pair0411 pair0411
    411 pair_query0411.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair0411
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0411 pair0411
      6 30 6 30 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query0411.permutations pair_query0411.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0411 pair0411
        411 411 172 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0411 pair_query0411
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 30 30
        0 0 6 30 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0408 ordered_query2040
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 30 6 30
        172 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query0432 ordered_query0432
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 6 30 6
        172 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query2016 ordered_query2016
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 30 6 6
        0 0 30 6 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2040 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2016 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_0411_0472 :
    rowColumnCheck integerGrams directData pair0411 472 = true := by
  apply row_decoded_column integerGrams directData pair0411 pair0472
    472 pair_query0472.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair0472
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0411 pair0472
      6 30 7 31 0
      0 0 0 0
      pair_query0411.permutations pair_query0472.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0411 pair0472
        411 472 172 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0411 pair_query0472
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 31 30
        8 1 21 16 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query2107
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0856 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 31 7 30
        164 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0433 ordered_query0499
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 7 31 6
        164 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2017 ordered_query2083
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 31 7 6
        8 1 6 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2041 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0271 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0411_0651 :
    rowColumnCheck integerGrams directData pair0411 651 = true := by
  apply row_decoded_column integerGrams directData pair0411 pair0651
    651 pair_query0651.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair0651
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0411 pair0651
      6 30 10 36 0
      0 0 0 0
      pair_query0411.permutations pair_query0651.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0411 pair0651
        411 651 172 3 2 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0411 pair_query0651
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 36 30
        64 1 32 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query2442
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1296 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 36 10 30
        236 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0438 ordered_query0700
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 10 36 6
        236 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2020 ordered_query2418
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 36 10 6
        64 1 6 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2046 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0262 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0411_0868 :
    rowColumnCheck integerGrams directData pair0411 868 = true := by
  apply row_decoded_column integerGrams directData pair0411 pair0868
    868 pair_query0868.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair0868
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0411 pair0868
      6 30 14 35 0
      0 0 0 0
      pair_query0411.permutations pair_query0868.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0411 pair0868
        411 868 172 3 2 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0411 pair_query0868
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 35 30
        68 1 22 16 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query2375
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0896 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 35 14 30
        232 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0437 ordered_query0968
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 14 35 6
        232 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2024 ordered_query2351
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 35 14 6
        68 1 6 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2045 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0272 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0411_1062 :
    rowColumnCheck integerGrams directData pair0411 1062 = true := by
  apply row_decoded_column integerGrams directData pair0411 pair1062
    1062 pair_query1062.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair1062
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0411 pair1062
      6 30 18 27 0
      0 0 0 0
      pair_query0411.permutations pair_query1062.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0411 pair1062
        411 1062 172 3 2 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0411 pair_query1062
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 27 30
        6 2 3 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0420 ordered_query1839
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 18 30
        170 2 2 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0429 ordered_query1236
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 18 27 6
        170 2 24 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2028 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0683 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 27 18 6
        6 2 24 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2037 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0684 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0411_1155 :
    rowColumnCheck integerGrams directData pair0411 1155 = true := by
  apply row_decoded_column integerGrams directData pair0411 pair1155
    1155 pair_query1155.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0411 pair1155
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0411 pair1155
      6 30 20 25 0
      0 0 0 0
      pair_query0411.permutations pair_query1155.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0411 pair1155
        411 1155 172 3 2 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0411 pair_query1155
        holo_map172 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 25 30
        138 2 2 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0422 ordered_query1705
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 20 30
        38 2 3 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0427 ordered_query1370
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 20 25 6
        38 2 24 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2030 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0684 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 30 25 20 6
        138 2 24 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2035 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0683 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0412_0229 :
    rowColumnCheck integerGrams directData pair0412 229 = true := by
  apply row_decoded_column integerGrams directData pair0412 pair0229
    229 pair_query0229.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0412 pair0229
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0412 pair0229
      6 31 3 34 0
      0 0 0 0
      pair_query0412.permutations pair_query0229.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0412 pair0229
        412 229 164 3 3 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0412 pair_query0229
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 34 31
        12 2 18 13 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0405 ordered_query2309
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 3 31
        168 2 2 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0436 ordered_query0232
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 3 34 6
        168 2 18 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2080 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 34 3 6
        12 2 4 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2111 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0121 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0412_0291 :
    rowColumnCheck integerGrams directData pair0412 291 = true := by
  apply row_decoded_column integerGrams directData pair0412 pair0291
    291 pair_query0291.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0412 pair0291
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0412 pair0291
      6 31 4 33 0
      0 0 0 0
      pair_query0412.permutations pair_query0291.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0412 pair0291
        412 291 164 3 3 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0412 pair_query0291
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 33 31
        136 1 11 36 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query2242
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0476 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 33 4 31
        44 3 3 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0435 ordered_query0299
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 4 33 6
        44 3 8 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2081 ordered_query2217
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 33 4 6
        136 1 26 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2110 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1041 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0412_0352 :
    rowColumnCheck integerGrams directData pair0412 352 = true := by
  apply row_decoded_column integerGrams directData pair0412 pair0352
    352 pair_query0352.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0412 pair0352
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0412 pair0352
      6 31 5 32 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0412.permutations pair_query0352.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0412 pair0352
        412 352 164 3 3 4 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0412 pair_query0352
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 32 31
        128 1 21 26 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query2175
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0866 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 5 31
        36 2 3 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0434 ordered_query0366
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 5 32 6
        36 2 11 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2082 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 32 5 6
        128 1 36 31 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2109 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1471 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0412_0412 :
    rowColumnCheck integerGrams directData pair0412 412 = true := by
  apply row_decoded_column integerGrams directData pair0412 pair0412
    412 pair_query0412.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0412 pair0412
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0412 pair0412
      6 31 6 31 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0412.permutations pair_query0412.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0412 pair0412
        412 412 164 3 3 3 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0412 pair_query0412
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 31 31
        0 0 6 31 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query2108
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0433 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 31 6 31
        164 3 3 3 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0433 ordered_query0433
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 6 31 6
        164 3 10 10 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2083 ordered_query2083
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 31 6 6
        0 0 31 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2108 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2083 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0412_0471 :
    rowColumnCheck integerGrams directData pair0412 471 = true := by
  apply row_decoded_column integerGrams directData pair0412 pair0471
    471 pair_query0471.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0412 pair0471
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0412 pair0471
      6 31 7 30 0
      0 0 0 0
      pair_query0412.permutations pair_query0471.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0412 pair0471
        412 471 164 3 3 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0412 pair_query0471
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 30 31
        8 1 21 6 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query2041
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0846 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 30 7 31
        172 3 2 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0432 ordered_query0500
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 7 30 6
        172 3 9 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2084 ordered_query2016
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 30 7 6
        8 1 16 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2107 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0671 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0412_0707 :
    rowColumnCheck integerGrams directData pair0412 707 = true := by
  apply row_decoded_column integerGrams directData pair0412 pair0707
    707 pair_query0707.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0412 pair0707
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0412 pair0707
      6 31 11 36 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0412.permutations pair_query0707.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0412 pair0707
        412 707 164 3 3 5 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0412 pair_query0707
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 36 31
        72 2 26 13 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0413 ordered_query2443
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0741 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 36 11 31
        236 3 5 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0438 ordered_query0768
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 11 36 6
        236 3 9 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2088 ordered_query2418
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 36 11 6
        72 2 4 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2113 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0135 (by decide +kernel))
  · exact scalar056_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0412_0920 :
    rowColumnCheck integerGrams directData pair0412 920 = true := by
  apply row_decoded_column integerGrams directData pair0412 pair0920
    920 pair_query0920.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0412 pair0920
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0412 pair0920
      6 31 15 35 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0412.permutations pair_query0920.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0412 pair0920
        412 920 164 3 3 6 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0412 pair_query0920
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 35 31
        76 2 22 13 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0417 ordered_query2376
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0629 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 35 15 31
        232 3 6 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0437 ordered_query1036
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 15 35 6
        232 3 9 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2092 ordered_query2351
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 35 15 6
        76 2 4 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2112 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0139 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0412_1110 :
    rowColumnCheck integerGrams directData pair0412 1110 = true := by
  apply row_decoded_column integerGrams directData pair0412 pair1110
    1110 pair_query1110.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0412 pair1110
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0412 pair1110
      6 31 19 27 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query0412.permutations pair_query1110.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0412 pair1110
        412 1110 164 3 3 8 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0412 pair_query1110
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 19 27 31
        14 3 3 15 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0421 ordered_query1840
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 19 31
        170 2 2 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0429 ordered_query1304
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 19 27 6
        170 2 26 11 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2096 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0739 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 27 19 6
        14 3 16 10 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2104 ordered_query1279
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_0412_1156 :
    rowColumnCheck integerGrams directData pair0412 1156 = true := by
  apply row_decoded_column integerGrams directData pair0412 pair1156
    1156 pair_query1156.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0412 pair1156
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0412 pair1156
      6 31 20 26 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0412.permutations pair_query1156.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0412 pair1156
        412 1156 164 3 3 7 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0412 pair_query1156
        holo_map164 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 26 31
        138 2 2 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0422 ordered_query1773
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 26 20 31
        46 3 3 15 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0428 ordered_query1371
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 20 26 6
        46 3 16 10 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2097 ordered_query1748
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 31 26 20 6
        138 2 26 11 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2103 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0739 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0413_0034 :
    rowColumnCheck integerGrams directData pair0413 34 = true := by
  apply row_decoded_column integerGrams directData pair0413 pair0034
    34 pair_query0034.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair0034
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0413 pair0034
      6 32 0 34 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0413.permutations pair_query0034.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0413 pair0034
        413 34 36 2 3 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0413 pair_query0034
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 34 32
        140 2 17 13 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0402 ordered_query2310
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0489 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 0 32
        168 2 2 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0436 ordered_query0032
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 0 34 6
        168 2 17 11 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2144 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 34 0 6
        140 2 4 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2178 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0112 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0413_0288 :
    rowColumnCheck integerGrams directData pair0413 288 = true := by
  apply row_decoded_column integerGrams directData pair0413 pair0288
    288 pair_query0288.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair0288
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0413 pair0288
      6 32 4 30 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0413.permutations pair_query0288.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0413 pair0288
        413 288 36 2 3 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0413 pair_query0288
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 30 32
        136 1 11 6 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query2042
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0446 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 30 4 32
        172 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0432 ordered_query0300
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 4 30 6
        172 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2148 ordered_query2016
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 30 4 6
        136 1 16 1 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2174 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0641 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0413_0351 :
    rowColumnCheck integerGrams directData pair0413 351 = true := by
  apply row_decoded_column integerGrams directData pair0413 pair0351
    351 pair_query0351.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair0351
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0413 pair0351
      6 32 5 31 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0413.permutations pair_query0351.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0413 pair0351
        413 351 36 2 3 2 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0413 pair_query0351
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 31 32
        128 1 21 36 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0407 ordered_query2109
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0876 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 31 5 32
        164 3 3 4 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0433 ordered_query0367
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 5 31 6
        164 3 9 10 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2149 ordered_query2083
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 31 5 6
        128 1 26 31 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2175 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1071 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0413_0413 :
    rowColumnCheck integerGrams directData pair0413 413 = true := by
  apply row_decoded_column integerGrams directData pair0413 pair0413
    413 pair_query0413.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair0413
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0413 pair0413
      6 32 6 32 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0413.permutations pair_query0413.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0413 pair0413
        413 413 36 2 3 3 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0413 pair_query0413
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 32 32
        0 0 6 32 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query2176
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0434 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 6 32
        36 2 3 3 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query0434 ordered_query0434
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 6 32 6
        36 2 12 12 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2150 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 32 6 6
        0 0 32 6 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2176 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2150 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0413_0474 :
    rowColumnCheck integerGrams directData pair0413 474 = true := by
  apply row_decoded_column integerGrams directData pair0413 pair0474
    474 pair_query0474.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair0474
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0413 pair0474
      6 32 7 33 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0413.permutations pair_query0474.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0413 pair0474
        413 474 36 2 3 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0413 pair_query0474
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 33 32
        8 1 21 36 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0409 ordered_query2243
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0876 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 33 7 32
        44 3 3 4 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0435 ordered_query0501
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 7 33 6
        44 3 9 10 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2151 ordered_query2217
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 33 7 6
        8 1 26 31 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2177 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1071 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0413_0536 :
    rowColumnCheck integerGrams directData pair0413 536 = true := by
  apply row_decoded_column integerGrams directData pair0413 pair0536
    536 pair_query0536.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair0536
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0413 pair0536
      6 32 8 36 0
      0 0 0 0
      pair_query0413.permutations pair_query0536.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0413 pair0536
        413 536 36 2 3 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0413 pair_query0536
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 36 32
        200 2 25 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0410 ordered_query2444
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0713 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 36 8 32
        236 3 5 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0438 ordered_query0568
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 8 36 6
        236 3 8 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2152 ordered_query2418
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 36 8 6
        200 2 4 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2180 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0132 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0413_0761 :
    rowColumnCheck integerGrams directData pair0413 761 = true := by
  apply row_decoded_column integerGrams directData pair0413 pair0761
    761 pair_query0761.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair0761
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0413 pair0761
      6 32 12 35 0
      0 0 0 0
      pair_query0413.permutations pair_query0761.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0413 pair0761
        413 761 36 2 3 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0413 pair_query0761
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 35 32
        204 2 21 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0414 ordered_query2377
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0601 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 35 12 32
        232 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0437 ordered_query0836
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 12 35 6
        232 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2156 ordered_query2351
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 35 12 6
        204 2 4 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2179 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0136 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0413_0963 :
    rowColumnCheck integerGrams directData pair0413 963 = true := by
  apply row_decoded_column integerGrams directData pair0413 pair0963
    963 pair_query0963.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair0963
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0413 pair0963
      6 32 16 27 0
      0 0 0 0
      pair_query0413.permutations pair_query0963.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0413 pair0963
        413 963 36 2 3 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0413 pair_query0963
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 16 27 32
        142 3 2 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0418 ordered_query1841
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 16 32
        170 2 2 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0429 ordered_query1104
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 16 27 6
        170 2 25 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2160 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0711 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 27 16 6
        142 3 16 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2171 ordered_query1078
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0295 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0413_1153 :
    rowColumnCheck integerGrams directData pair0413 1153 = true := by
  apply row_decoded_column integerGrams directData pair0413 pair1153
    1153 pair_query1153.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair1153
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0413 pair1153
      6 32 20 23 0
      0 0 0 0
      pair_query0413.permutations pair_query1153.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0413 pair1153
        413 1153 36 2 3 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0413 pair_query1153
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 23 32
        138 2 2 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0422 ordered_query1573
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 23 20 32
        174 3 2 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0425 ordered_query1372
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 20 23 6
        174 3 16 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2164 ordered_query1547
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 23 20 6
        138 2 25 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2167 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0711 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0413_1205 :
    rowColumnCheck integerGrams directData pair0413 1205 = true := by
  apply row_decoded_column integerGrams directData pair0413 pair1205
    1205 pair_query1205.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair1205
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0413 pair1205
      6 32 21 29 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0413.permutations pair_query1205.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0413 pair1205
        413 1205 36 2 3 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0413 pair_query1205
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 21 29 32
        202 3 6 15 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0423 ordered_query1975
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 29 21 32
        238 3 5 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0431 ordered_query1439
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 21 29 6
        238 3 16 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2165 ordered_query1949
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 29 21 6
        202 3 16 12 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2173 ordered_query1413
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0300 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0413_1249 :
    rowColumnCheck integerGrams directData pair0413 1249 = true := by
  apply row_decoded_column integerGrams directData pair0413 pair1249
    1249 pair_query1249.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair1249
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0413 pair1249
      6 32 22 28 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0413.permutations pair_query1249.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0413 pair1249
        413 1249 36 2 3 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0413 pair_query1249
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 22 28 32
        206 3 5 15 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0424 ordered_query1908
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 28 22 32
        234 3 6 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0430 ordered_query1506
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 22 28 6
        234 3 16 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2166 ordered_query1882
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 28 22 6
        206 3 16 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2172 ordered_query1480
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0301 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0413_1932 :
    rowColumnCheck integerGrams directData pair0413 1932 = true := by
  apply row_decoded_column integerGrams directData pair0413 pair1932
    1932 pair_query1932.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair1932
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0413 pair1932
      6 32 41 46 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0413.permutations pair_query1932.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0413 pair1932
        413 1932 36 2 3 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0413 pair_query1932
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 46 32
        137 2 2 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0443 ordered_query3114
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 46 41 32
        173 4 0 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0448 ordered_query2779
        mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 41 46 6
        173 4 1 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2185 ordered_query3088
        mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 46 41 6
        137 2 7 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2190 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0207 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0413_2147 :
    rowColumnCheck integerGrams directData pair0413 2147 = true := by
  apply row_decoded_column integerGrams directData pair0413 pair2147
    2147 pair_query2147.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair2147
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0413 pair2147
      6 32 51 56 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0413.permutations pair_query2147.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0413 pair2147
        413 2147 36 2 3 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0413 pair_query2147
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 56 32
        153 2 2 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0453 ordered_query3784
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 56 51 32
        189 4 0 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0458 ordered_query3449
        mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 51 56 6
        189 4 1 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2195 ordered_query3758
        mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 56 51 6
        153 2 7 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2200 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0207 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0413_2262 :
    rowColumnCheck integerGrams directData pair0413 2262 = true := by
  apply row_decoded_column integerGrams directData pair0413 pair2262
    2262 pair_query2262.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0413 pair2262
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0413 pair2262
      6 32 61 66 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0413.permutations pair_query2262.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0413 pair2262
        413 2262 36 2 3 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0413 pair_query2262
        holo_map036 holo_dim2 holo_nums2
        entry_holo2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 61 66 32
        152 2 2 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0463 ordered_query4454
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 66 61 32
        188 4 0 4 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0468 ordered_query4119
        First066Data.first066_mixed_map188 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0004 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 61 66 6
        188 4 1 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2205 ordered_query4428
        First066Data.first066_mixed_map188 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0011 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 32 66 61 6
        152 2 7 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2210 ordered_query4093
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0207 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0414_0100 :
    rowColumnCheck integerGrams directData pair0414 100 = true := by
  apply row_decoded_column integerGrams directData pair0414 pair0100
    100 pair_query0100.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0414 pair0100
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0414 pair0100
      6 33 1 34 0
      0 0 0 0
      pair_query0414.permutations pair_query0100.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0414 pair0100
        414 100 44 3 3 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0414 pair_query0100
        holo_map044 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 34 33
        132 2 18 13 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0403 ordered_query2311
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 1 33
        168 2 2 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0436 ordered_query0100
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 1 34 6
        168 2 19 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2212 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0543 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 34 1 6
        132 2 4 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2245 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0121 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0414_0289 :
    rowColumnCheck integerGrams directData pair0414 289 = true := by
  apply row_decoded_column integerGrams directData pair0414 pair0289
    289 pair_query0289.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0414 pair0289
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0414 pair0289
      6 33 4 31 0
      0 0 0 0
      pair_query0414.permutations pair_query0289.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0414 pair0289
        414 289 44 3 3 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0414 pair_query0289
        holo_map044 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 31 33
        136 1 11 26 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query2110
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0466 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 31 4 33
        164 3 3 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0433 ordered_query0301
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 4 31 6
        164 3 8 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2215 ordered_query2083
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 31 4 6
        136 1 36 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2242 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1441 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0414_0350 :
    rowColumnCheck integerGrams directData pair0414 350 = true := by
  apply row_decoded_column integerGrams directData pair0414 pair0350
    350 pair_query0350.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0414 pair0350
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0414 pair0350
      6 33 5 30 0
      0 0 0 0
      pair_query0414.permutations pair_query0350.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0414 pair0350
        414 350 44 3 3 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0414 pair_query0350
        holo_map044 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 30 33
        128 1 21 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query2043
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0846 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 30 5 33
        172 3 2 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0432 ordered_query0368
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 5 30 6
        172 3 10 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2216 ordered_query2016
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 30 5 6
        128 1 16 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2241 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0671 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0414_0414 :
    rowColumnCheck integerGrams directData pair0414 414 = true := by
  apply row_decoded_column integerGrams directData pair0414 pair0414
    414 pair_query0414.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0414 pair0414
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0414 pair0414
      6 33 6 33 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0414.permutations pair_query0414.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0414 pair0414
        414 414 44 3 3 3 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0414 pair_query0414
        holo_map044 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 33 33
        0 0 6 33 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query2244
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0435 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 33 6 33
        44 3 3 3 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0435 ordered_query0435
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 6 33 6
        44 3 10 10 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2217 ordered_query2217
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 33 6 6
        0 0 33 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2244 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2217 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0414_0473 :
    rowColumnCheck integerGrams directData pair0414 473 = true := by
  apply row_decoded_column integerGrams directData pair0414 pair0473
    473 pair_query0473.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0414 pair0473
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0414 pair0473
      6 33 7 32 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0414.permutations pair_query0473.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0414 pair0473
        414 473 44 3 3 4 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0414 pair_query0473
        holo_map044 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 32 33
        8 1 21 26 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query2177
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0866 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 7 33
        36 2 3 4 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0434 ordered_query0502
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 7 32 6
        36 2 13 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2218 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0376 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 32 7 6
        8 1 36 31 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2243 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1471 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0414_0594 :
    rowColumnCheck integerGrams directData pair0414 594 = true := by
  apply row_decoded_column integerGrams directData pair0414 pair0594
    594 pair_query0594.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0414 pair0594
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0414 pair0594
      6 33 9 36 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0414.permutations pair_query0594.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0414 pair0594
        414 594 44 3 3 5 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0414 pair_query0594
        holo_map044 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 36 33
        192 2 26 13 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0411 ordered_query2445
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0741 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 36 9 33
        236 3 5 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0438 ordered_query0636
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 9 36 6
        236 3 10 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2220 ordered_query2418
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 36 9 6
        192 2 4 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2247 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0135 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0414_0815 :
    rowColumnCheck integerGrams directData pair0414 815 = true := by
  apply row_decoded_column integerGrams directData pair0414 pair0815
    815 pair_query0815.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0414 pair0815
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0414 pair0815
      6 33 13 35 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0414.permutations pair_query0815.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0414 pair0815
        414 815 44 3 3 6 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0414 pair_query0815
        holo_map044 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 35 33
        196 2 22 13 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0415 ordered_query2378
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0629 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 35 13 33
        232 3 6 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0437 ordered_query0904
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 13 35 6
        232 3 10 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2224 ordered_query2351
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 35 13 6
        196 2 4 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2246 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0139 (by decide +kernel))
  · exact scalar056_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0414_1013 :
    rowColumnCheck integerGrams directData pair0414 1013 = true := by
  apply row_decoded_column integerGrams directData pair0414 pair1013
    1013 pair_query1013.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0414 pair1013
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0414 pair1013
      6 33 17 27 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0414.permutations pair_query1013.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0414 pair1013
        414 1013 44 3 3 8 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0414 pair_query1013
        holo_map044 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 17 27 33
        134 3 3 15 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0419 ordered_query1842
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 17 33
        170 2 2 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0429 ordered_query1172
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 17 27 6
        170 2 27 11 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2228 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0767 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 27 17 6
        134 3 16 10 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2238 ordered_query1145
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_0414_1154 :
    rowColumnCheck integerGrams directData pair0414 1154 = true := by
  apply row_decoded_column integerGrams directData pair0414 pair1154
    1154 pair_query1154.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0414 pair1154
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0414 pair1154
      6 33 20 24 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0414.permutations pair_query1154.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0414 pair1154
        414 1154 44 3 3 7 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0414 pair_query1154
        holo_map044 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 24 33
        138 2 2 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0422 ordered_query1641
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 24 20 33
        166 3 3 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0426 ordered_query1373
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 20 24 6
        166 3 16 10 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2231 ordered_query1614
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 33 24 20 6
        138 2 27 11 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2235 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0767 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0415_0032 :
    rowColumnCheck integerGrams directData pair0415 32 = true := by
  apply row_decoded_column integerGrams directData pair0415 pair0032
    32 pair_query0032.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair0032
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0415 pair0032
      6 34 0 32 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0415.permutations pair_query0032.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0415 pair0032
        415 32 168 2 2 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0415 pair_query0032
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 32 34
        140 2 17 4 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0402 ordered_query2178
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0480 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 0 34
        36 2 3 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0434 ordered_query0034
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 0 32 6
        36 2 17 12 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2278 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0488 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 32 0 6
        140 2 13 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2310 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0364 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0415_0099 :
    rowColumnCheck integerGrams directData pair0415 99 = true := by
  apply row_decoded_column integerGrams directData pair0415 pair0099
    99 pair_query0099.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair0099
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0415 pair0099
      6 34 1 33 0
      0 0 0 0
      pair_query0415.permutations pair_query0099.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0415 pair0099
        415 99 168 2 2 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0415 pair_query0099
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 33 34
        132 2 18 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0403 ordered_query2245
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0508 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 33 1 34
        44 3 3 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0435 ordered_query0101
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 1 33 6
        44 3 11 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2279 ordered_query2217
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 33 1 6
        132 2 13 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2311 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0373 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0415_0161 :
    rowColumnCheck integerGrams directData pair0415 161 = true := by
  apply row_decoded_column integerGrams directData pair0415 pair0161
    161 pair_query0161.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair0161
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0415 pair0161
      6 34 2 30 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0415.permutations pair_query0161.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0415 pair0161
        415 161 168 2 2 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0415 pair_query0161
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 30 34
        4 1 12 6 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query2044
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0486 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 30 2 34
        172 3 2 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0432 ordered_query0168
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 2 30 6
        172 3 11 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2280 ordered_query2016
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 30 2 6
        4 1 16 2 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2308 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0642 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0415_0226 :
    rowColumnCheck integerGrams directData pair0415 226 = true := by
  apply row_decoded_column integerGrams directData pair0415 pair0226
    226 pair_query0226.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair0226
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0415 pair0226
      6 34 3 31 0
      0 0 0 0
      pair_query0415.permutations pair_query0226.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0415 pair0226
        415 226 168 2 2 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0415 pair_query0226
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 31 34
        12 2 18 4 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0405 ordered_query2111
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0508 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 31 3 34
        164 3 3 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0433 ordered_query0235
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 3 31 6
        164 3 11 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2281 ordered_query2083
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 31 3 6
        12 2 13 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2309 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0373 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0415_0415 :
    rowColumnCheck integerGrams directData pair0415 415 = true := by
  apply row_decoded_column integerGrams directData pair0415 pair0415
    415 pair_query0415.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair0415
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0415 pair0415
      6 34 6 34 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0415.permutations pair_query0415.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0415 pair0415
        415 415 168 2 2 2 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0415 pair_query0415
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 34 34
        0 0 6 34 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query2312
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0436 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 6 34
        168 2 2 2 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query0436 ordered_query0436
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 6 34 6
        168 2 11 11 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2284 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 34 6 6
        0 0 34 6 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2312 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2284 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0415_0650 :
    rowColumnCheck integerGrams directData pair0415 650 = true := by
  apply row_decoded_column integerGrams directData pair0415 pair0650
    650 pair_query0650.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair0650
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0415 pair0650
      6 34 10 35 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0415.permutations pair_query0650.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0415 pair0650
        415 650 168 2 2 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0415 pair_query0650
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 35 34
        64 1 32 26 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0412 ordered_query2379
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1306 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 35 10 34
        232 3 6 5 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0437 ordered_query0704
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 10 35 6
        232 3 13 12 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2288 ordered_query2351
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 35 10 6
        64 1 36 22 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2313 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1462 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0415_0869 :
    rowColumnCheck integerGrams directData pair0415 869 = true := by
  apply row_decoded_column integerGrams directData pair0415 pair0869
    869 pair_query0869.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair0869
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0415 pair0869
      6 34 14 36 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0415.permutations pair_query0869.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0415 pair0869
        415 869 168 2 2 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0415 pair_query0869
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 36 34
        68 1 22 36 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0416 ordered_query2446
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0916 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 36 14 34
        236 3 5 6 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0438 ordered_query0972
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 14 36 6
        236 3 12 13 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2292 ordered_query2418
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 36 14 6
        68 1 26 32 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2314 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1072 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0415_0961 :
    rowColumnCheck integerGrams directData pair0415 961 = true := by
  apply row_decoded_column integerGrams directData pair0415 pair0961
    961 pair_query0961.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair0961
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0415 pair0961
      6 34 16 25 0
      0 0 0 0
      pair_query0415.permutations pair_query0961.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0415 pair0961
        415 961 168 2 2 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0415 pair_query0961
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 16 25 34
        142 3 2 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0418 ordered_query1709
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 16 34
        38 2 3 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0427 ordered_query1106
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 16 25 6
        38 2 25 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2294 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0712 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 25 16 6
        142 3 17 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2303 ordered_query1078
        mixed_map142 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0313 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0415_1012 :
    rowColumnCheck integerGrams directData pair0415 1012 = true := by
  apply row_decoded_column integerGrams directData pair0415 pair1012
    1012 pair_query1012.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair1012
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0415 pair1012
      6 34 17 26 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0415.permutations pair_query1012.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0415 pair1012
        415 1012 168 2 2 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0415 pair_query1012
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 17 26 34
        134 3 3 14 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0419 ordered_query1776
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 26 17 34
        46 3 3 14 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0428 ordered_query1173
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 17 26 6
        46 3 17 10 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2295 ordered_query1748
        mixed_map046 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 26 17 6
        134 3 17 10 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2304 ordered_query1145
        mixed_map134 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0316 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0415_1058 :
    rowColumnCheck integerGrams directData pair0415 1058 = true := by
  apply row_decoded_column integerGrams directData pair0415 pair1058
    1058 pair_query1058.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair1058
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0415 pair1058
      6 34 18 23 0
      0 0 0 0
      pair_query0415.permutations pair_query1058.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0415 pair1058
        415 1058 168 2 2 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0415 pair_query1058
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 23 34
        6 2 3 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0420 ordered_query1575
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 23 18 34
        174 3 2 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0425 ordered_query1240
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 18 23 6
        174 3 17 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2296 ordered_query1547
        mixed_map174 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 23 18 6
        6 2 25 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2301 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0712 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0415_1107 :
    rowColumnCheck integerGrams directData pair0415 1107 = true := by
  apply row_decoded_column integerGrams directData pair0415 pair1107
    1107 pair_query1107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair1107
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0415 pair1107
      6 34 19 24 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0415.permutations pair_query1107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0415 pair1107
        415 1107 168 2 2 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0415 pair_query1107
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 19 24 34
        14 3 3 14 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0421 ordered_query1642
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 24 19 34
        166 3 3 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0426 ordered_query1307
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 19 24 6
        166 3 17 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2297 ordered_query1614
        mixed_map166 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 24 19 6
        14 3 17 10 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2302 ordered_query1279
        mixed_map014 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0316 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0415_1879 :
    rowColumnCheck integerGrams directData pair0415 1879 = true := by
  apply row_decoded_column integerGrams directData pair0415 pair1879
    1879 pair_query1879.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair1879
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0415 pair1879
      6 34 39 46 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0415.permutations pair_query1879.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0415 pair1879
        415 1879 168 2 2 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0415 pair_query1879
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 46 34
        5 2 3 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0441 ordered_query3116
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 46 39 34
        173 4 0 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0448 ordered_query2647
        mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 39 46 6
        173 4 2 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2317 ordered_query3088
        mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 46 39 6
        5 2 7 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2324 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0208 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0415_2114 :
    rowColumnCheck integerGrams directData pair0415 2114 = true := by
  apply row_decoded_column integerGrams directData pair0415 pair2114
    2114 pair_query2114.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair2114
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0415 pair2114
      6 34 49 56 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0415.permutations pair_query2114.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0415 pair2114
        415 2114 168 2 2 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0415 pair_query2114
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 56 34
        21 2 3 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0451 ordered_query3786
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 56 49 34
        189 4 0 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0458 ordered_query3317
        mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 49 56 6
        189 4 2 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2327 ordered_query3758
        mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 56 49 6
        21 2 7 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2334 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0208 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0415_2249 :
    rowColumnCheck integerGrams directData pair0415 2249 = true := by
  apply row_decoded_column integerGrams directData pair0415 pair2249
    2249 pair_query2249.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0415 pair2249
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0415 pair2249
      6 34 59 66 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0415.permutations pair_query2249.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0415 pair2249
        415 2249 168 2 2 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0415 pair_query2249
        holo_map168 holo_dim2 holo_nums2
        entry_holo2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 66 34
        20 2 3 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0461 ordered_query4456
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 66 59 34
        188 4 0 3 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0468 ordered_query3987
        First066Data.first066_mixed_map188 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0003 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 59 66 6
        188 4 2 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2337 ordered_query4428
        First066Data.first066_mixed_map188 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0017 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 34 66 59 6
        20 2 7 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2344 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0208 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0416_0167 :
    rowColumnCheck integerGrams directData pair0416 167 = true := by
  apply row_decoded_column integerGrams directData pair0416 pair0167
    167 pair_query0167.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0416 pair0167
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0416 pair0167
      6 35 2 36 0
      0 0 0 0
      pair_query0416.permutations pair_query0167.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0416 pair0167
        416 167 232 3 6 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0416 pair_query0167
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 36 35
        4 1 12 36 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query2447
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0516 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 36 2 35
        236 3 5 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0438 ordered_query0169
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 2 36 6
        236 3 11 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2347 ordered_query2418
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 36 2 6
        4 1 26 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2381 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1042 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0416_0416 :
    rowColumnCheck integerGrams directData pair0416 416 = true := by
  apply row_decoded_column integerGrams directData pair0416 pair0416
    416 pair_query0416.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0416 pair0416
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0416 pair0416
      6 35 6 35 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0416.permutations pair_query0416.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0416 pair0416
        416 416 232 3 6 6 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0416 pair_query0416
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 35 35
        0 0 6 35 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query2380
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0437 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 35 6 35
        232 3 6 6 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0437 ordered_query0437
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 6 35 6
        232 3 12 12 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2351 ordered_query2351
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 35 6 6
        0 0 35 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2380 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2351 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0416_0649 :
    rowColumnCheck integerGrams directData pair0416 649 = true := by
  apply row_decoded_column integerGrams directData pair0416 pair0649
    649 pair_query0649.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0416 pair0649
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0416 pair0649
      6 35 10 34 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0416.permutations pair_query0649.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0416 pair0649
        416 649 232 3 6 5 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0416 pair_query0649
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 34 35
        64 1 32 36 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query2313
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 10 35
        168 2 2 3 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0436 ordered_query0705
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 10 34 6
        168 2 12 11 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2355 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 34 10 6
        64 1 26 22 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2379 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1062 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0416_0758 :
    rowColumnCheck integerGrams directData pair0416 758 = true := by
  apply row_decoded_column integerGrams directData pair0416 pair0758
    758 pair_query0758.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0416 pair0758
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0416 pair0758
      6 35 12 32 0
      0 0 0 0
      pair_query0416.permutations pair_query0758.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0416 pair0758
        416 758 232 3 6 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0416 pair_query0758
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 32 35
        204 2 21 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0414 ordered_query2179
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0592 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 12 35
        36 2 3 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0434 ordered_query0839
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 12 32 6
        36 2 18 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2357 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0516 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 32 12 6
        204 2 13 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2377 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0388 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0416_0813 :
    rowColumnCheck integerGrams directData pair0416 813 = true := by
  apply row_decoded_column integerGrams directData pair0416 pair0813
    813 pair_query0813.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0416 pair0813
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0416 pair0813
      6 35 13 33 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0416.permutations pair_query0813.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0416 pair0813
        416 813 232 3 6 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0416 pair_query0813
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 33 35
        196 2 22 4 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0415 ordered_query2246
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0620 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 33 13 35
        44 3 3 6 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0435 ordered_query0906
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 13 33 6
        44 3 12 10 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2358 ordered_query2217
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 33 13 6
        196 2 13 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2378 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0391 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0416_0863 :
    rowColumnCheck integerGrams directData pair0416 863 = true := by
  apply row_decoded_column integerGrams directData pair0416 pair0863
    863 pair_query0863.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0416 pair0863
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0416 pair0863
      6 35 14 30 0
      0 0 0 0
      pair_query0416.permutations pair_query0863.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0416 pair0863
        416 863 232 3 6 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0416 pair_query0863
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 30 35
        68 1 22 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query2045
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0886 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 30 14 35
        172 3 2 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0432 ordered_query0973
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 14 30 6
        172 3 12 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2359 ordered_query2016
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 30 14 6
        68 1 16 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2375 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0672 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0416_0916 :
    rowColumnCheck integerGrams directData pair0416 916 = true := by
  apply row_decoded_column integerGrams directData pair0416 pair0916
    916 pair_query0916.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0416 pair0916
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0416 pair0916
      6 35 15 31 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0416.permutations pair_query0916.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0416 pair0916
        416 916 232 3 6 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0416 pair_query0916
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 31 35
        76 2 22 4 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0417 ordered_query2112
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0620 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 31 15 35
        164 3 3 6 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0433 ordered_query1040
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 15 31 6
        164 3 12 10 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2360 ordered_query2083
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 31 15 6
        76 2 13 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2376 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0391 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0416_1064 :
    rowColumnCheck integerGrams directData pair0416 1064 = true := by
  apply row_decoded_column integerGrams directData pair0416 pair1064
    1064 pair_query1064.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0416 pair1064
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0416 pair1064
      6 35 18 29 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0416.permutations pair_query1064.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0416 pair1064
        416 1064 232 3 6 8 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0416 pair_query1064
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 29 35
        6 2 3 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0420 ordered_query1978
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 29 18 35
        238 3 5 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0431 ordered_query1241
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 18 29 6
        238 3 17 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2363 ordered_query1949
        mixed_map238 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 29 18 6
        6 2 26 12 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2374 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0740 (by decide +kernel))
  · exact scalar056_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0416_1246 :
    rowColumnCheck integerGrams directData pair0416 1246 = true := by
  apply row_decoded_column integerGrams directData pair0416 pair1246
    1246 pair_query1246.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0416 pair1246
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0416 pair1246
      6 35 22 25 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0416.permutations pair_query1246.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0416 pair1246
        416 1246 232 3 6 7 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0416 pair_query1246
        holo_map232 holo_dim3 holo_nums3
        entry_holo3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 22 25 35
        206 3 5 14 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0424 ordered_query1710
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 22 35
        38 2 3 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0427 ordered_query1509
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 22 25 6
        38 2 26 12 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2367 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0740 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 35 25 22 6
        206 3 17 13 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2370 ordered_query1480
        mixed_map206 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0319 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_0417_0166 :
    rowColumnCheck integerGrams directData pair0417 166 = true := by
  apply row_decoded_column integerGrams directData pair0417 pair0166
    166 pair_query0166.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0417 pair0166
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0417 pair0166
      6 36 2 35 0
      0 0 0 0
      pair_query0417.permutations pair_query0166.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0417 pair0166
        417 166 236 3 5 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0417 pair_query0166
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 35 36
        4 1 12 26 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query2381
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0506 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 35 2 36
        232 3 6 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0437 ordered_query0170
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 2 35 6
        232 3 11 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2414 ordered_query2351
        mixed_map232 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 35 2 6
        4 1 36 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2447 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1442 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0417_0417 :
    rowColumnCheck integerGrams directData pair0417 417 = true := by
  apply row_decoded_column integerGrams directData pair0417 pair0417
    417 pair_query0417.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0417 pair0417
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0417 pair0417
      6 36 6 36 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0417.permutations pair_query0417.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0417 pair0417
        417 417 236 3 5 5 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0417 pair_query0417
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 36 36
        0 0 6 36 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query2448
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0438 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 36 6 36
        236 3 5 5 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0438 ordered_query0438
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 6 36 6
        236 3 13 13 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2418 ordered_query2418
        mixed_map236 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 36 6 6
        0 0 36 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2448 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2418 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0417_0532 :
    rowColumnCheck integerGrams directData pair0417 532 = true := by
  apply row_decoded_column integerGrams directData pair0417 pair0532
    532 pair_query0532.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0417 pair0532
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0417 pair0532
      6 36 8 32 0
      0 0 0 0
      pair_query0417.permutations pair_query0532.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0417 pair0532
        417 532 236 3 5 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0417 pair_query0532
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 32 36
        200 2 25 4 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0410 ordered_query2180
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0704 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 8 36
        36 2 3 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0434 ordered_query0572
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 8 32 6
        36 2 19 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2420 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0544 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 32 8 6
        200 2 13 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2444 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0384 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0417_0591 :
    rowColumnCheck integerGrams directData pair0417 591 = true := by
  apply row_decoded_column integerGrams directData pair0417 pair0591
    591 pair_query0591.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0417 pair0591
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0417 pair0591
      6 36 9 33 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0417.permutations pair_query0591.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0417 pair0591
        417 591 236 3 5 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0417 pair_query0591
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 33 36
        192 2 26 4 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0411 ordered_query2247
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0732 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 33 9 36
        44 3 3 5 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0435 ordered_query0639
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 9 33 6
        44 3 13 10 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2421 ordered_query2217
        mixed_map044 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 33 9 6
        192 2 13 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2445 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0387 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0417_0645 :
    rowColumnCheck integerGrams directData pair0417 645 = true := by
  apply row_decoded_column integerGrams directData pair0417 pair0645
    645 pair_query0645.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0417 pair0645
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0417 pair0645
      6 36 10 30 0
      0 0 0 0
      pair_query0417.permutations pair_query0645.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0417 pair0645
        417 645 236 3 5 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0417 pair_query0645
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 30 36
        64 1 32 6 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query2046
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1286 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 30 10 36
        172 3 2 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0432 ordered_query0706
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 10 30 6
        172 3 13 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2422 ordered_query2016
        mixed_map172 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 30 10 6
        64 1 16 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2442 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0662 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0417_0702 :
    rowColumnCheck integerGrams directData pair0417 702 = true := by
  apply row_decoded_column integerGrams directData pair0417 pair0702
    702 pair_query0702.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0417 pair0702
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0417 pair0702
      6 36 11 31 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0417.permutations pair_query0702.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0417 pair0702
        417 702 236 3 5 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0417 pair_query0702
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 31 36
        72 2 26 4 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0413 ordered_query2113
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0732 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 31 11 36
        164 3 3 5 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0433 ordered_query0773
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 11 31 6
        164 3 13 10 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2423 ordered_query2083
        mixed_map164 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 31 11 6
        72 2 13 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2443 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0387 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0417_0867 :
    rowColumnCheck integerGrams directData pair0417 867 = true := by
  apply row_decoded_column integerGrams directData pair0417 pair0867
    867 pair_query0867.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0417 pair0867
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0417 pair0867
      6 36 14 34 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0417.permutations pair_query0867.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0417 pair0867
        417 867 236 3 5 6 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0417 pair_query0867
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 34 36
        68 1 22 26 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query2314
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0906 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 14 36
        168 2 2 4 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0436 ordered_query0974
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 14 34 6
        168 2 13 11 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2426 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 34 14 6
        68 1 36 32 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2446 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1472 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0417_1063 :
    rowColumnCheck integerGrams directData pair0417 1063 = true := by
  apply row_decoded_column integerGrams directData pair0417 pair1063
    1063 pair_query1063.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0417 pair1063
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0417 pair1063
      6 36 18 28 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0417.permutations pair_query1063.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0417 pair1063
        417 1063 236 3 5 8 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0417 pair_query1063
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 28 36
        6 2 3 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0420 ordered_query1912
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 28 18 36
        234 3 6 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0430 ordered_query1242
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 18 28 6
        234 3 17 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2430 ordered_query1882
        mixed_map234 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 28 18 6
        6 2 27 12 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2440 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0768 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0417_1201 :
    rowColumnCheck integerGrams directData pair0417 1201 = true := by
  apply row_decoded_column integerGrams directData pair0417 pair1201
    1201 pair_query1201.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0417 pair1201
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0417 pair1201
      6 36 21 25 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query0417.permutations pair_query1201.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0417 pair1201
        417 1201 236 3 5 7 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0417 pair_query1201
        holo_map236 holo_dim3 holo_nums3
        entry_holo3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 21 25 36
        202 3 6 14 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0423 ordered_query1711
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 21 36
        38 2 3 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0427 ordered_query1443
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 21 25 6
        38 2 27 12 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2433 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0768 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 36 25 21 6
        202 3 17 12 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2437 ordered_query1413
        mixed_map202 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0318 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_0418_0172 :
    rowColumnCheck integerGrams directData pair0418 172 = true := by
  apply row_decoded_column integerGrams directData pair0418 pair0172
    172 pair_query0172.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0418 pair0172
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0418 pair0172
      6 37 2 41 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0418.permutations pair_query0172.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0418 pair0172
        418 172 141 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0418 pair_query0172
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 41 37
        4 1 12 17 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0404 ordered_query2784
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0497 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 2 37
        137 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0443 ordered_query0171
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 2 41 6
        137 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2481 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 41 2 6
        4 1 7 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2520 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0282 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0418_0297 :
    rowColumnCheck integerGrams directData pair0418 297 = true := by
  apply row_decoded_column integerGrams directData pair0418 pair0297
    297 pair_query0297.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0418 pair0297
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0418 pair0297
      6 37 4 39 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0418.permutations pair_query0297.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0418 pair0297
        418 297 141 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0418 pair_query0297
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 39 37
        136 1 11 17 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0406 ordered_query2650
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0457 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 4 37
        5 2 3 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0441 ordered_query0305
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 4 39 6
        5 2 10 12 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query2483 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 39 4 6
        136 1 7 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query2518 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0281 (by decide +kernel))
  · exact scalar036_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0418_0360 :
    rowColumnCheck integerGrams directData pair0418 360 = true := by
  apply row_decoded_column integerGrams directData pair0418 pair0360
    360 pair_query0360.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0418 pair0360
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0418 pair0360
      6 37 5 40 0
      0 0 0 0
      pair_query0418.permutations pair_query0360.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0418 pair0360
        418 360 141 3 2 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0418 pair_query0360
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 40 37
        128 1 21 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query2717
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0857 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 40 5 37
        13 3 3 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0442 ordered_query0372
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 5 40 6
        13 3 7 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2484 ordered_query2686
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 40 5 6
        128 1 7 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2519 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0311 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0418_0418 :
    rowColumnCheck integerGrams directData pair0418 418 = true := by
  apply row_decoded_column integerGrams directData pair0418 pair0418
    418 pair_query0418.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0418 pair0418
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0418 pair0418
      6 37 6 37 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query0418.permutations pair_query0418.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0418 pair0418
        418 418 141 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0418 pair_query0418
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 37 37
        0 0 6 37 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0408 ordered_query2516
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0439 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 37 6 37
        141 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query0439 ordered_query0439
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 6 37 6
        141 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query2485 ordered_query2485
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 37 6 6
        0 0 37 6 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query2516 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2485 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_0418_0479 :
    rowColumnCheck integerGrams directData pair0418 479 = true := by
  apply row_decoded_column integerGrams directData pair0418 pair0479
    479 pair_query0479.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0418 pair0479
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0418 pair0479
      6 37 7 38 0
      0 0 0 0
      pair_query0418.permutations pair_query0479.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0418 pair0479
        418 479 141 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0418 pair_query0479
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 38 37
        8 1 21 17 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query2583
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0857 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 38 7 37
        133 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0440 ordered_query0506
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 7 38 6
        133 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2486 ordered_query2552
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 38 7 6
        8 1 7 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2517 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0311 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0418_0658 :
    rowColumnCheck integerGrams directData pair0418 658 = true := by
  apply row_decoded_column integerGrams directData pair0418 pair0658
    658 pair_query0658.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0418 pair0658
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0418 pair0658
      6 37 10 43 0
      0 0 0 0
      pair_query0418.permutations pair_query0658.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0418 pair0658
        418 658 141 3 2 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0418 pair_query0658
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 43 37
        64 1 32 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query2918
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1297 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 43 10 37
        205 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0445 ordered_query0707
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 10 43 6
        205 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2489 ordered_query2887
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 43 10 6
        64 1 7 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2522 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0302 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0418_0875 :
    rowColumnCheck integerGrams directData pair0418 875 = true := by
  apply row_decoded_column integerGrams directData pair0418 pair0875
    875 pair_query0875.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0418 pair0875
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0418 pair0875
      6 37 14 42 0
      0 0 0 0
      pair_query0418.permutations pair_query0875.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0418 pair0875
        418 875 141 3 2 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0418 pair_query0875
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 42 37
        68 1 22 17 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query2851
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0897 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 42 14 37
        201 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0444 ordered_query0975
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 14 42 6
        201 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2493 ordered_query2820
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 42 14 6
        68 1 7 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2521 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0312 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0418_2119 :
    rowColumnCheck integerGrams directData pair0418 2119 = true := by
  apply row_decoded_column integerGrams directData pair0418 pair2119
    2119 pair_query2119.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0418 pair2119
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0418 pair2119
      6 37 49 61 0
      0 0 0 0
      pair_query0418.permutations pair_query2119.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0418 pair2119
        418 2119 141 3 2 7 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0418 pair_query2119
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 61 37
        21 2 3 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0451 ordered_query4124
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 61 49 37
        152 2 2 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0463 ordered_query3320
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 49 61 6
        152 2 24 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2528 ordered_query4093
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0683 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 61 49 6
        21 2 20 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2540 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0572 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0418_2150 :
    rowColumnCheck integerGrams directData pair0418 2150 = true := by
  apply row_decoded_column integerGrams directData pair0418 pair2150
    2150 pair_query2150.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0418 pair2150
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0418 pair2150
      6 37 51 59 0
      0 0 0 0
      pair_query0418.permutations pair_query2150.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0418 pair2150
        418 2150 141 3 2 8 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0418 pair_query2150
        holo_map141 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 59 37
        153 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0453 ordered_query3990
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 51 37
        20 2 3 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0461 ordered_query3454
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 51 59 6
        20 2 24 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2530 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0684 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 37 59 51 6
        153 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2538 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0419_0236 :
    rowColumnCheck integerGrams directData pair0419 236 = true := by
  apply row_decoded_column integerGrams directData pair0419 pair0236
    236 pair_query0236.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0419 pair0236
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0419 pair0236
      6 38 3 41 0
      0 0 0 0
      pair_query0419.permutations pair_query0236.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0419 pair0236
        419 236 133 3 3 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0419 pair_query0236
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 41 38
        12 2 18 14 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0405 ordered_query2785
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 3 38
        137 2 2 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0443 ordered_query0239
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 3 41 6
        137 2 18 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2549 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 41 3 6
        12 2 5 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2587 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0149 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0419_0298 :
    rowColumnCheck integerGrams directData pair0419 298 = true := by
  apply row_decoded_column integerGrams directData pair0419 pair0298
    298 pair_query0298.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0419 pair0298
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0419 pair0298
      6 38 4 40 0
      0 0 0 0
      pair_query0419.permutations pair_query0298.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0419 pair0298
        419 298 133 3 3 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0419 pair_query0298
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 40 38
        136 1 11 37 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query2718
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0477 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 40 4 38
        13 3 3 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0442 ordered_query0306
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 4 40 6
        13 3 8 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2550 ordered_query2686
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 40 4 6
        136 1 27 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2586 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1081 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0419_0359 :
    rowColumnCheck integerGrams directData pair0419 359 = true := by
  apply row_decoded_column integerGrams directData pair0419 pair0359
    359 pair_query0359.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0419 pair0359
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0419 pair0359
      6 38 5 39 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0419.permutations pair_query0359.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0419 pair0359
        419 359 133 3 3 4 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0419 pair_query0359
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 39 38
        128 1 21 27 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query2651
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0867 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 5 38
        5 2 3 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0441 ordered_query0373
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 5 39 6
        5 2 11 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2551 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 39 5 6
        128 1 37 31 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2585 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1511 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0419_0419 :
    rowColumnCheck integerGrams directData pair0419 419 = true := by
  apply row_decoded_column integerGrams directData pair0419 pair0419
    419 pair_query0419.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0419 pair0419
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0419 pair0419
      6 38 6 38 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0419.permutations pair_query0419.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0419 pair0419
        419 419 133 3 3 3 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0419 pair_query0419
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 38 38
        0 0 6 38 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query2584
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0440 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 38 6 38
        133 3 3 3 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0440 ordered_query0440
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 6 38 6
        133 3 10 10 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2552 ordered_query2552
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 38 6 6
        0 0 38 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2584 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2552 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0419_0478 :
    rowColumnCheck integerGrams directData pair0419 478 = true := by
  apply row_decoded_column integerGrams directData pair0419 pair0478
    478 pair_query0478.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0419 pair0478
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0419 pair0478
      6 38 7 37 0
      0 0 0 0
      pair_query0419.permutations pair_query0478.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0419 pair0478
        419 478 133 3 3 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0419 pair_query0478
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 37 38
        8 1 21 7 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query2517
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0847 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 37 7 38
        141 3 2 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0439 ordered_query0507
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 7 37 6
        141 3 9 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2553 ordered_query2485
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 37 7 6
        8 1 17 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2583 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0711 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0419_0714 :
    rowColumnCheck integerGrams directData pair0419 714 = true := by
  apply row_decoded_column integerGrams directData pair0419 pair0714
    714 pair_query0714.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0419 pair0714
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0419 pair0714
      6 38 11 43 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0419.permutations pair_query0714.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0419 pair0714
        419 714 133 3 3 5 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0419 pair_query0714
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 43 38
        72 2 26 14 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0413 ordered_query2919
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0742 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 43 11 38
        205 3 5 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0445 ordered_query0775
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 11 43 6
        205 3 9 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2557 ordered_query2887
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 43 11 6
        72 2 5 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2589 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0163 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0419_0927 :
    rowColumnCheck integerGrams directData pair0419 927 = true := by
  apply row_decoded_column integerGrams directData pair0419 pair0927
    927 pair_query0927.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0419 pair0927
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0419 pair0927
      6 38 15 42 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0419.permutations pair_query0927.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0419 pair0927
        419 927 133 3 3 6 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0419 pair_query0927
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 42 38
        76 2 22 14 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0417 ordered_query2852
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0630 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 42 15 38
        201 3 6 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0444 ordered_query1043
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 15 42 6
        201 3 9 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2561 ordered_query2820
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 42 15 6
        76 2 5 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2588 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0167 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0419_2136 :
    rowColumnCheck integerGrams directData pair0419 2136 = true := by
  apply row_decoded_column integerGrams directData pair0419 pair2136
    2136 pair_query2136.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0419 pair2136
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0419 pair2136
      6 38 50 61 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query0419.permutations pair_query2136.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0419 pair2136
        419 2136 133 3 3 7 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0419 pair_query2136
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 50 61 38
        29 3 3 17 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0452 ordered_query4125
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 61 50 38
        152 2 2 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0463 ordered_query3388
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 50 61 6
        152 2 26 11 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2596 ordered_query4093
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0739 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 61 50 6
        29 3 14 10 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2607 ordered_query3356
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_0419_2151 :
    rowColumnCheck integerGrams directData pair0419 2151 = true := by
  apply row_decoded_column integerGrams directData pair0419 pair2151
    2151 pair_query2151.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0419 pair2151
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0419 pair2151
      6 38 51 60 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0419.permutations pair_query2151.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0419 pair2151
        419 2151 133 3 3 8 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0419 pair_query2151
        holo_map133 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 60 38
        153 2 2 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0453 ordered_query4058
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 60 51 38
        28 3 3 15 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0462 ordered_query3455
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 51 60 6
        28 3 16 10 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2597 ordered_query4026
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 38 60 51 6
        153 2 22 11 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2606 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0627 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0420_0041 :
    rowColumnCheck integerGrams directData pair0420 41 = true := by
  apply row_decoded_column integerGrams directData pair0420 pair0041
    41 pair_query0041.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair0041
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0420 pair0041
      6 39 0 41 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0420.permutations pair_query0041.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0420 pair0041
        420 41 5 2 3 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0420 pair_query0041
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 41 39
        140 2 17 14 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0402 ordered_query2786
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0490 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 0 39
        137 2 2 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0443 ordered_query0039
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 0 41 6
        137 2 17 11 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2613 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 41 0 6
        140 2 5 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2654 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0140 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0420_0295 :
    rowColumnCheck integerGrams directData pair0420 295 = true := by
  apply row_decoded_column integerGrams directData pair0420 pair0295
    295 pair_query0295.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair0295
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0420 pair0295
      6 39 4 37 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0420.permutations pair_query0295.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0420 pair0295
        420 295 5 2 3 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0420 pair_query0295
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 37 39
        136 1 11 7 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query2518
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 37 4 39
        141 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0439 ordered_query0307
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 4 37 6
        141 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2617 ordered_query2485
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 37 4 6
        136 1 17 1 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2650 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0681 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0420_0358 :
    rowColumnCheck integerGrams directData pair0420 358 = true := by
  apply row_decoded_column integerGrams directData pair0420 pair0358
    358 pair_query0358.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair0358
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0420 pair0358
      6 39 5 38 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0420.permutations pair_query0358.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0420 pair0358
        420 358 5 2 3 2 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0420 pair_query0358
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 38 39
        128 1 21 37 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0407 ordered_query2585
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0877 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 38 5 39
        133 3 3 4 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0440 ordered_query0374
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 5 38 6
        133 3 9 10 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2618 ordered_query2552
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 38 5 6
        128 1 27 31 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2651 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1111 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0420_0420 :
    rowColumnCheck integerGrams directData pair0420 420 = true := by
  apply row_decoded_column integerGrams directData pair0420 pair0420
    420 pair_query0420.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair0420
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0420 pair0420
      6 39 6 39 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0420.permutations pair_query0420.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0420 pair0420
        420 420 5 2 3 3 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0420 pair_query0420
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 39 39
        0 0 6 39 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query2652
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0441 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 6 39
        5 2 3 3 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query0441 ordered_query0441
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 6 39 6
        5 2 12 12 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2619 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 39 6 6
        0 0 39 6 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2652 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2619 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0420_0481 :
    rowColumnCheck integerGrams directData pair0420 481 = true := by
  apply row_decoded_column integerGrams directData pair0420 pair0481
    481 pair_query0481.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair0481
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0420 pair0481
      6 39 7 40 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0420.permutations pair_query0481.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0420 pair0481
        420 481 5 2 3 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0420 pair_query0481
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 40 39
        8 1 21 37 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0409 ordered_query2719
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0877 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 40 7 39
        13 3 3 4 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0442 ordered_query0508
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 7 40 6
        13 3 9 10 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2620 ordered_query2686
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 40 7 6
        8 1 27 31 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2653 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1111 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0420_0543 :
    rowColumnCheck integerGrams directData pair0420 543 = true := by
  apply row_decoded_column integerGrams directData pair0420 pair0543
    543 pair_query0543.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair0543
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0420 pair0543
      6 39 8 43 0
      0 0 0 0
      pair_query0420.permutations pair_query0543.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0420 pair0543
        420 543 5 2 3 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0420 pair_query0543
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 43 39
        200 2 25 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0410 ordered_query2920
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0714 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 43 8 39
        205 3 5 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0445 ordered_query0575
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 8 43 6
        205 3 8 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2621 ordered_query2887
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 43 8 6
        200 2 5 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2656 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0160 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0420_0768 :
    rowColumnCheck integerGrams directData pair0420 768 = true := by
  apply row_decoded_column integerGrams directData pair0420 pair0768
    768 pair_query0768.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair0768
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0420 pair0768
      6 39 12 42 0
      0 0 0 0
      pair_query0420.permutations pair_query0768.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0420 pair0768
        420 768 5 2 3 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0420 pair_query0768
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 42 39
        204 2 21 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0414 ordered_query2853
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0602 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 42 12 39
        201 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0444 ordered_query0843
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 12 42 6
        201 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2625 ordered_query2820
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 42 12 6
        204 2 5 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2655 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0164 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0420_1174 :
    rowColumnCheck integerGrams directData pair0420 1174 = true := by
  apply row_decoded_column integerGrams directData pair0420 pair1174
    1174 pair_query1174.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair1174
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0420 pair1174
      6 39 20 44 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0420.permutations pair_query1174.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0420 pair1174
        420 1174 5 2 3 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0420 pair_query1174
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 44 39
        138 2 2 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0422 ordered_query2987
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 44 20 39
        143 4 0 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0446 ordered_query1379
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 20 44 6
        143 4 3 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2633 ordered_query2954
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 44 20 6
        138 2 5 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2657 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0151 (by decide +kernel))
  · exact scalar063_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0420_1476 :
    rowColumnCheck integerGrams directData pair0420 1476 = true := by
  apply row_decoded_column integerGrams directData pair0420 pair1476
    1476 pair_query1476.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair1476
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0420 pair1476
      6 39 27 45 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0420.permutations pair_query1476.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0420 pair1476
        420 1476 5 2 3 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0420 pair_query1476
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 45 39
        170 2 2 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0429 ordered_query3054
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 45 27 39
        175 4 0 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0447 ordered_query1848
        mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 27 45 6
        175 4 3 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2640 ordered_query3021
        mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 45 27 6
        170 2 5 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2658 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0151 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0420_1729 :
    rowColumnCheck integerGrams directData pair0420 1729 = true := by
  apply row_decoded_column integerGrams directData pair0420 pair1729
    1729 pair_query1729.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair1729
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0420 pair1729
      6 39 34 46 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0420.permutations pair_query1729.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0420 pair1729
        420 1729 5 2 3 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0420 pair_query1729
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 46 39
        168 2 2 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0436 ordered_query3121
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 46 34 39
        173 4 0 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0448 ordered_query2317
        mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 34 46 6
        173 4 3 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2647 ordered_query3088
        mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 46 34 6
        168 2 5 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2659 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0151 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0420_2082 :
    rowColumnCheck integerGrams directData pair0420 2082 = true := by
  apply row_decoded_column integerGrams directData pair0420 pair2082
    2082 pair_query2082.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair2082
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0420 pair2082
      6 39 47 61 0
      0 0 0 0
      pair_query0420.permutations pair_query2082.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0420 pair2082
        420 2082 5 2 3 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0420 pair_query2082
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 47 61 39
        157 3 2 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0449 ordered_query4126
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 61 47 39
        152 2 2 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0463 ordered_query3188
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 47 61 6
        152 2 25 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2660 ordered_query4093
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0711 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 61 47 6
        157 3 14 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2674 ordered_query3155
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0420_2148 :
    rowColumnCheck integerGrams directData pair0420 2148 = true := by
  apply row_decoded_column integerGrams directData pair0420 pair2148
    2148 pair_query2148.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair2148
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0420 pair2148
      6 39 51 57 0
      0 0 0 0
      pair_query0420.permutations pair_query2148.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0420 pair2148
        420 2148 5 2 3 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0420 pair_query2148
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 57 39
        153 2 2 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0453 ordered_query3858
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 57 51 39
        156 3 2 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0459 ordered_query3456
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 51 57 6
        156 3 16 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2664 ordered_query3825
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 57 51 6
        153 2 21 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2670 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0599 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0420_2169 :
    rowColumnCheck integerGrams directData pair0420 2169 = true := by
  apply row_decoded_column integerGrams directData pair0420 pair2169
    2169 pair_query2169.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair2169
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0420 pair2169
      6 39 52 63 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0420.permutations pair_query2169.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0420 pair2169
        420 2169 5 2 3 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0420 pair_query2169
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 52 63 39
        217 3 6 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0454 ordered_query4260
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 63 52 39
        220 3 5 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0465 ordered_query3523
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 52 63 6
        220 3 16 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2665 ordered_query4227
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 63 52 6
        217 3 14 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2676 ordered_query3490
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0264 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0420_2182 :
    rowColumnCheck integerGrams directData pair0420 2182 = true := by
  apply row_decoded_column integerGrams directData pair0420 pair2182
    2182 pair_query2182.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0420 pair2182
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0420 pair2182
      6 39 53 62 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0420.permutations pair_query2182.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0420 pair2182
        420 2182 5 2 3 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0420 pair_query2182
        holo_map005 holo_dim2 holo_nums2
        entry_holo2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 53 62 39
        221 3 5 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0455 ordered_query4193
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 62 53 39
        216 3 6 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0464 ordered_query3590
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 53 62 6
        216 3 16 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2666 ordered_query4160
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 39 62 53 6
        221 3 14 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2675 ordered_query3557
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0421_0107 :
    rowColumnCheck integerGrams directData pair0421 107 = true := by
  apply row_decoded_column integerGrams directData pair0421 pair0107
    107 pair_query0107.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0421 pair0107
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0421 pair0107
      6 40 1 41 0
      0 0 0 0
      pair_query0421.permutations pair_query0107.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0421 pair0107
        421 107 13 3 3 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0421 pair_query0107
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 41 40
        132 2 18 14 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0403 ordered_query2787
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 1 40
        137 2 2 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0443 ordered_query0107
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 1 41 6
        137 2 19 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2681 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0543 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 41 1 6
        132 2 5 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2721 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0149 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0421_0296 :
    rowColumnCheck integerGrams directData pair0421 296 = true := by
  apply row_decoded_column integerGrams directData pair0421 pair0296
    296 pair_query0296.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0421 pair0296
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0421 pair0296
      6 40 4 38 0
      0 0 0 0
      pair_query0421.permutations pair_query0296.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0421 pair0296
        421 296 13 3 3 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0421 pair_query0296
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 38 40
        136 1 11 27 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query2586
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0467 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 38 4 40
        133 3 3 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0440 ordered_query0308
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 4 38 6
        133 3 8 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2684 ordered_query2552
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 38 4 6
        136 1 37 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query2718 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1481 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0421_0357 :
    rowColumnCheck integerGrams directData pair0421 357 = true := by
  apply row_decoded_column integerGrams directData pair0421 pair0357
    357 pair_query0357.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0421 pair0357
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0421 pair0357
      6 40 5 37 0
      0 0 0 0
      pair_query0421.permutations pair_query0357.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0421 pair0357
        421 357 13 3 3 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0421 pair_query0357
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 37 40
        128 1 21 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query2519
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0847 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 37 5 40
        141 3 2 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0439 ordered_query0375
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 5 37 6
        141 3 10 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2685 ordered_query2485
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 37 5 6
        128 1 17 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2717 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0711 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0421_0421 :
    rowColumnCheck integerGrams directData pair0421 421 = true := by
  apply row_decoded_column integerGrams directData pair0421 pair0421
    421 pair_query0421.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0421 pair0421
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0421 pair0421
      6 40 6 40 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0421.permutations pair_query0421.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0421 pair0421
        421 421 13 3 3 3 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0421 pair_query0421
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 40 40
        0 0 6 40 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query2720
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0442 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 40 6 40
        13 3 3 3 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0442 ordered_query0442
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 6 40 6
        13 3 10 10 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2686 ordered_query2686
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 40 6 6
        0 0 40 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2720 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2686 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0421_0480 :
    rowColumnCheck integerGrams directData pair0421 480 = true := by
  apply row_decoded_column integerGrams directData pair0421 pair0480
    480 pair_query0480.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0421 pair0480
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0421 pair0480
      6 40 7 39 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0421.permutations pair_query0480.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0421 pair0480
        421 480 13 3 3 4 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0421 pair_query0480
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 39 40
        8 1 21 27 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query2653
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0867 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 7 40
        5 2 3 4 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0441 ordered_query0509
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 7 39 6
        5 2 13 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2687 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0376 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 39 7 6
        8 1 37 31 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2719 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1511 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0421_0601 :
    rowColumnCheck integerGrams directData pair0421 601 = true := by
  apply row_decoded_column integerGrams directData pair0421 pair0601
    601 pair_query0601.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0421 pair0601
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0421 pair0601
      6 40 9 43 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0421.permutations pair_query0601.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0421 pair0601
        421 601 13 3 3 5 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0421 pair_query0601
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 43 40
        192 2 26 14 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0411 ordered_query2921
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0742 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 43 9 40
        205 3 5 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0445 ordered_query0643
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 9 43 6
        205 3 10 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2689 ordered_query2887
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 43 9 6
        192 2 5 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2723 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0163 (by decide +kernel))
  · exact scalar056_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0421_0822 :
    rowColumnCheck integerGrams directData pair0421 822 = true := by
  apply row_decoded_column integerGrams directData pair0421 pair0822
    822 pair_query0822.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0421 pair0822
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0421 pair0822
      6 40 13 42 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0421.permutations pair_query0822.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0421 pair0822
        421 822 13 3 3 6 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0421 pair_query0822
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 42 40
        196 2 22 14 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0415 ordered_query2854
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0630 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 42 13 40
        201 3 6 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0444 ordered_query0911
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 13 42 6
        201 3 10 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2693 ordered_query2820
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 42 13 6
        196 2 5 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2722 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0167 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0421_2101 :
    rowColumnCheck integerGrams directData pair0421 2101 = true := by
  apply row_decoded_column integerGrams directData pair0421 pair2101
    2101 pair_query2101.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0421 pair2101
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0421 pair2101
      6 40 48 61 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0421.permutations pair_query2101.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0421 pair2101
        421 2101 13 3 3 7 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0421 pair_query2101
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 48 61 40
        149 3 3 17 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0450 ordered_query4127
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 61 48 40
        152 2 2 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0463 ordered_query3256
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 48 61 6
        152 2 27 11 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2728 ordered_query4093
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0767 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 61 48 6
        149 3 14 10 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2741 ordered_query3222
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_0421_2149 :
    rowColumnCheck integerGrams directData pair0421 2149 = true := by
  apply row_decoded_column integerGrams directData pair0421 pair2149
    2149 pair_query2149.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0421 pair2149
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0421 pair2149
      6 40 51 58 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0421.permutations pair_query2149.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0421 pair2149
        421 2149 13 3 3 8 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0421 pair_query2149
        holo_map013 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 58 40
        153 2 2 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0453 ordered_query3926
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 58 51 40
        148 3 3 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0460 ordered_query3457
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 51 58 6
        148 3 16 10 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2731 ordered_query3892
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 40 58 51 6
        153 2 23 11 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2738 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0655 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0422_0039 :
    rowColumnCheck integerGrams directData pair0422 39 = true := by
  apply row_decoded_column integerGrams directData pair0422 pair0039
    39 pair_query0039.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair0039
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0422 pair0039
      6 41 0 39 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0422.permutations pair_query0039.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0422 pair0039
        422 39 137 2 2 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0422 pair_query0039
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 39 41
        140 2 17 5 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0402 ordered_query2654
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0481 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 0 41
        5 2 3 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0441 ordered_query0041
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 0 39 6
        5 2 17 12 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query2747 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0488 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 39 0 6
        140 2 14 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query2786 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0392 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0422_0106 :
    rowColumnCheck integerGrams directData pair0422 106 = true := by
  apply row_decoded_column integerGrams directData pair0422 pair0106
    106 pair_query0106.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair0106
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0422 pair0106
      6 41 1 40 0
      0 0 0 0
      pair_query0422.permutations pair_query0106.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0422 pair0106
        422 106 137 2 2 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0422 pair_query0106
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 40 41
        132 2 18 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0403 ordered_query2721
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 40 1 41
        13 3 3 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0442 ordered_query0108
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 1 40 6
        13 3 11 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2748 ordered_query2686
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 40 1 6
        132 2 14 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2787 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0401 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0422_0168 :
    rowColumnCheck integerGrams directData pair0422 168 = true := by
  apply row_decoded_column integerGrams directData pair0422 pair0168
    168 pair_query0168.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair0168
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0422 pair0168
      6 41 2 37 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0422.permutations pair_query0168.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0422 pair0168
        422 168 137 2 2 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0422 pair_query0168
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 37 41
        4 1 12 7 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query2520
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 37 2 41
        141 3 2 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0439 ordered_query0175
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 2 37 6
        141 3 11 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query2749 ordered_query2485
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 37 2 6
        4 1 17 2 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query2784 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0682 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0422_0233 :
    rowColumnCheck integerGrams directData pair0422 233 = true := by
  apply row_decoded_column integerGrams directData pair0422 pair0233
    233 pair_query0233.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair0233
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0422 pair0233
      6 41 3 38 0
      0 0 0 0
      pair_query0422.permutations pair_query0233.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0422 pair0233
        422 233 137 2 2 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0422 pair_query0233
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 38 41
        12 2 18 5 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0405 ordered_query2587
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 38 3 41
        133 3 3 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0440 ordered_query0242
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 3 38 6
        133 3 11 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2750 ordered_query2552
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 38 3 6
        12 2 14 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2785 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0401 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0422_0422 :
    rowColumnCheck integerGrams directData pair0422 422 = true := by
  apply row_decoded_column integerGrams directData pair0422 pair0422
    422 pair_query0422.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair0422
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0422 pair0422
      6 41 6 41 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0422.permutations pair_query0422.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0422 pair0422
        422 422 137 2 2 2 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0422 pair_query0422
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 41 41
        0 0 6 41 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query2788
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0443 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 6 41
        137 2 2 2 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query0443 ordered_query0443
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 6 41 6
        137 2 11 11 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query2753 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 41 6 6
        0 0 41 6 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query2788 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2753 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0422_0657 :
    rowColumnCheck integerGrams directData pair0422 657 = true := by
  apply row_decoded_column integerGrams directData pair0422 pair0657
    657 pair_query0657.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair0657
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0422 pair0657
      6 41 10 42 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0422.permutations pair_query0657.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0422 pair0657
        422 657 137 2 2 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0422 pair_query0657
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 42 41
        64 1 32 27 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0412 ordered_query2855
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1307 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 42 10 41
        201 3 6 5 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0444 ordered_query0711
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 10 42 6
        201 3 13 12 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2757 ordered_query2820
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 42 10 6
        64 1 37 22 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2789 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1502 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0422_0876 :
    rowColumnCheck integerGrams directData pair0422 876 = true := by
  apply row_decoded_column integerGrams directData pair0422 pair0876
    876 pair_query0876.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair0876
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0422 pair0876
      6 41 14 43 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0422.permutations pair_query0876.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0422 pair0876
        422 876 137 2 2 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0422 pair_query0876
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 43 41
        68 1 22 37 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0416 ordered_query2922
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0917 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 43 14 41
        205 3 5 6 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0445 ordered_query0979
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 14 43 6
        205 3 12 13 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query2761 ordered_query2887
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 43 14 6
        68 1 27 32 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query2790 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1112 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0422_1079 :
    rowColumnCheck integerGrams directData pair0422 1079 = true := by
  apply row_decoded_column integerGrams directData pair0422 pair1079
    1079 pair_query1079.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair1079
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0422 pair1079
      6 41 18 44 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0422.permutations pair_query1079.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0422 pair1079
        422 1079 137 2 2 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0422 pair_query1079
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 44 41
        6 2 3 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0420 ordered_query2989
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 44 18 41
        143 4 0 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0446 ordered_query1247
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 18 44 6
        143 4 4 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2765 ordered_query2954
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 44 18 6
        6 2 5 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2791 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0152 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0422_1395 :
    rowColumnCheck integerGrams directData pair0422 1395 = true := by
  apply row_decoded_column integerGrams directData pair0422 pair1395
    1395 pair_query1395.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair1395
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0422 pair1395
      6 41 25 45 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0422.permutations pair_query1395.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0422 pair1395
        422 1395 137 2 2 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0422 pair_query1395
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 45 41
        38 2 3 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0427 ordered_query3056
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 45 25 41
        175 4 0 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0447 ordered_query1716
        mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 25 45 6
        175 4 4 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2772 ordered_query3021
        mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 45 25 6
        38 2 5 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2792 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0152 (by decide +kernel))
  · exact scalar063_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0422_1662 :
    rowColumnCheck integerGrams directData pair0422 1662 = true := by
  apply row_decoded_column integerGrams directData pair0422 pair1662
    1662 pair_query1662.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair1662
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0422 pair1662
      6 41 32 46 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0422.permutations pair_query1662.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0422 pair1662
        422 1662 137 2 2 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0422 pair_query1662
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 46 41
        36 2 3 14 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0434 ordered_query3123
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0098 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 46 32 41
        173 4 0 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0448 ordered_query2185
        mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 32 46 6
        173 4 4 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query2779 ordered_query3088
        mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 46 32 6
        36 2 5 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query2793 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0152 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0422_2080 :
    rowColumnCheck integerGrams directData pair0422 2080 = true := by
  apply row_decoded_column integerGrams directData pair0422 pair2080
    2080 pair_query2080.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair2080
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0422 pair2080
      6 41 47 59 0
      0 0 0 0
      pair_query0422.permutations pair_query2080.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0422 pair2080
        422 2080 137 2 2 10 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0422 pair_query2080
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 47 59 41
        157 3 2 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0449 ordered_query3994
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 47 41
        20 2 3 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0461 ordered_query3190
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 47 59 6
        20 2 25 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2794 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0712 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 59 47 6
        157 3 15 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2806 ordered_query3155
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0277 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0422_2100 :
    rowColumnCheck integerGrams directData pair0422 2100 = true := by
  apply row_decoded_column integerGrams directData pair0422 pair2100
    2100 pair_query2100.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair2100
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0422 pair2100
      6 41 48 60 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0422.permutations pair_query2100.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0422 pair2100
        422 2100 137 2 2 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0422 pair_query2100
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 48 60 41
        149 3 3 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0450 ordered_query4061
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 60 48 41
        28 3 3 14 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0462 ordered_query3257
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 48 60 6
        28 3 17 10 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2795 ordered_query4026
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 60 48 6
        149 3 15 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query2807 ordered_query3222
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0422_2115 :
    rowColumnCheck integerGrams directData pair0422 2115 = true := by
  apply row_decoded_column integerGrams directData pair0422 pair2115
    2115 pair_query2115.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair2115
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0422 pair2115
      6 41 49 57 0
      0 0 0 0
      pair_query0422.permutations pair_query2115.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0422 pair2115
        422 2115 137 2 2 11 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0422 pair_query2115
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 57 41
        21 2 3 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0451 ordered_query3860
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 57 49 41
        156 3 2 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0459 ordered_query3324
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 49 57 6
        156 3 17 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query2796 ordered_query3825
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 57 49 6
        21 2 21 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query2804 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0600 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0422_2133 :
    rowColumnCheck integerGrams directData pair0422 2133 = true := by
  apply row_decoded_column integerGrams directData pair0422 pair2133
    2133 pair_query2133.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0422 pair2133
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0422 pair2133
      6 41 50 58 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0422.permutations pair_query2133.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0422 pair2133
        422 2133 137 2 2 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0422 pair_query2133
        holo_map137 holo_dim2 holo_nums2
        entry_holo2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 50 58 41
        29 3 3 16 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0452 ordered_query3927
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 58 50 41
        148 3 3 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0460 ordered_query3391
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 50 58 6
        148 3 17 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2797 ordered_query3892
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 41 58 50 6
        29 3 15 10 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query2805 ordered_query3356
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0423_0174 :
    rowColumnCheck integerGrams directData pair0423 174 = true := by
  apply row_decoded_column integerGrams directData pair0423 pair0174
    174 pair_query0174.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair0174
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0423 pair0174
      6 42 2 43 0
      0 0 0 0
      pair_query0423.permutations pair_query0174.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0423 pair0174
        423 174 201 3 6 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0423 pair_query0174
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 43 42
        4 1 12 37 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query2923
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0517 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 43 2 42
        205 3 5 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0445 ordered_query0176
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 2 43 6
        205 3 11 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2816 ordered_query2887
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 43 2 6
        4 1 27 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2857 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1082 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0423_0423 :
    rowColumnCheck integerGrams directData pair0423 423 = true := by
  apply row_decoded_column integerGrams directData pair0423 pair0423
    423 pair_query0423.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair0423
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0423 pair0423
      6 42 6 42 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0423.permutations pair_query0423.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0423 pair0423
        423 423 201 3 6 6 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0423 pair_query0423
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 42 42
        0 0 6 42 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query2856
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0444 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 42 6 42
        201 3 6 6 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0444 ordered_query0444
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 6 42 6
        201 3 12 12 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2820 ordered_query2820
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 42 6 6
        0 0 42 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2856 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2820 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0423_0656 :
    rowColumnCheck integerGrams directData pair0423 656 = true := by
  apply row_decoded_column integerGrams directData pair0423 pair0656
    656 pair_query0656.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair0656
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0423 pair0656
      6 42 10 41 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0423.permutations pair_query0656.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0423 pair0656
        423 656 201 3 6 5 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0423 pair_query0656
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 41 42
        64 1 32 37 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query2789
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1317 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 10 42
        137 2 2 3 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0443 ordered_query0712
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 10 41 6
        137 2 12 11 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2824 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 41 10 6
        64 1 27 22 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2855 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1102 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0423_0765 :
    rowColumnCheck integerGrams directData pair0423 765 = true := by
  apply row_decoded_column integerGrams directData pair0423 pair0765
    765 pair_query0765.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair0765
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0423 pair0765
      6 42 12 39 0
      0 0 0 0
      pair_query0423.permutations pair_query0765.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0423 pair0765
        423 765 201 3 6 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0423 pair_query0765
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 39 42
        204 2 21 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0414 ordered_query2655
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0593 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 12 42
        5 2 3 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0441 ordered_query0846
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 12 39 6
        5 2 18 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2826 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0516 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 39 12 6
        204 2 14 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2853 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0416 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0423_0820 :
    rowColumnCheck integerGrams directData pair0423 820 = true := by
  apply row_decoded_column integerGrams directData pair0423 pair0820
    820 pair_query0820.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair0820
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0423 pair0820
      6 42 13 40 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0423.permutations pair_query0820.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0423 pair0820
        423 820 201 3 6 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0423 pair_query0820
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 40 42
        196 2 22 5 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0415 ordered_query2722
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0621 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 40 13 42
        13 3 3 6 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0442 ordered_query0913
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 13 40 6
        13 3 12 10 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2827 ordered_query2686
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 40 13 6
        196 2 14 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2854 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0419 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0423_0870 :
    rowColumnCheck integerGrams directData pair0423 870 = true := by
  apply row_decoded_column integerGrams directData pair0423 pair0870
    870 pair_query0870.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair0870
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0423 pair0870
      6 42 14 37 0
      0 0 0 0
      pair_query0423.permutations pair_query0870.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0423 pair0870
        423 870 201 3 6 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0423 pair_query0870
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 37 42
        68 1 22 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query2521
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0887 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 37 14 42
        141 3 2 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0439 ordered_query0980
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 14 37 6
        141 3 12 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2828 ordered_query2485
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 37 14 6
        68 1 17 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2851 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0712 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0423_0923 :
    rowColumnCheck integerGrams directData pair0423 923 = true := by
  apply row_decoded_column integerGrams directData pair0423 pair0923
    923 pair_query0923.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair0923
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0423 pair0923
      6 42 15 38 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0423.permutations pair_query0923.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0423 pair0923
        423 923 201 3 6 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0423 pair_query0923
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 38 42
        76 2 22 5 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0417 ordered_query2588
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0621 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 38 15 42
        133 3 3 6 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0440 ordered_query1047
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 15 38 6
        133 3 12 10 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2829 ordered_query2552
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 38 15 6
        76 2 14 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2852 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0419 (by decide +kernel))
  · exact scalar056_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0423_2121 :
    rowColumnCheck integerGrams directData pair0423 2121 = true := by
  apply row_decoded_column integerGrams directData pair0423 pair2121
    2121 pair_query2121.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair2121
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0423 pair2121
      6 42 49 63 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0423.permutations pair_query2121.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0423 pair2121
        423 2121 201 3 6 7 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0423 pair_query2121
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 63 42
        21 2 3 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0451 ordered_query4263
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 63 49 42
        220 3 5 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0465 ordered_query3325
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 49 63 6
        220 3 17 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2863 ordered_query4227
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 63 49 6
        21 2 22 12 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2877 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0628 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0423_2179 :
    rowColumnCheck integerGrams directData pair0423 2179 = true := by
  apply row_decoded_column integerGrams directData pair0423 pair2179
    2179 pair_query2179.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0423 pair2179
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0423 pair2179
      6 42 53 59 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0423.permutations pair_query2179.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0423 pair2179
        423 2179 201 3 6 8 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0423 pair_query2179
        holo_map201 holo_dim3 holo_nums3
        entry_holo3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 53 59 42
        221 3 5 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0455 ordered_query3995
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 53 42
        20 2 3 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0461 ordered_query3593
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 53 59 6
        20 2 26 12 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2867 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0740 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 42 59 53 6
        221 3 15 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2873 ordered_query3557
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0283 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_0424_0173 :
    rowColumnCheck integerGrams directData pair0424 173 = true := by
  apply row_decoded_column integerGrams directData pair0424 pair0173
    173 pair_query0173.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0424 pair0173
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0424 pair0173
      6 43 2 42 0
      0 0 0 0
      pair_query0424.permutations pair_query0173.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0424 pair0173
        424 173 205 3 5 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0424 pair_query0173
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 42 43
        4 1 12 27 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query2857
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0507 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 42 2 43
        201 3 6 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0444 ordered_query0177
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 2 42 6
        201 3 11 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query2883 ordered_query2820
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 42 2 6
        4 1 37 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query2923 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1482 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0424_0424 :
    rowColumnCheck integerGrams directData pair0424 424 = true := by
  apply row_decoded_column integerGrams directData pair0424 pair0424
    424 pair_query0424.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0424 pair0424
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0424 pair0424
      6 43 6 43 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0424.permutations pair_query0424.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0424 pair0424
        424 424 205 3 5 5 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0424 pair_query0424
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 43 43
        0 0 6 43 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query2924
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0445 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 43 6 43
        205 3 5 5 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0445 ordered_query0445
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 6 43 6
        205 3 13 13 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query2887 ordered_query2887
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 43 6 6
        0 0 43 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query2924 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2887 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0424_0539 :
    rowColumnCheck integerGrams directData pair0424 539 = true := by
  apply row_decoded_column integerGrams directData pair0424 pair0539
    539 pair_query0539.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0424 pair0539
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0424 pair0539
      6 43 8 39 0
      0 0 0 0
      pair_query0424.permutations pair_query0539.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0424 pair0539
        424 539 205 3 5 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0424 pair_query0539
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 39 43
        200 2 25 5 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0410 ordered_query2656
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0705 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 8 43
        5 2 3 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0441 ordered_query0579
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 8 39 6
        5 2 19 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query2889 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0544 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 39 8 6
        200 2 14 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query2920 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0412 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0424_0598 :
    rowColumnCheck integerGrams directData pair0424 598 = true := by
  apply row_decoded_column integerGrams directData pair0424 pair0598
    598 pair_query0598.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0424 pair0598
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0424 pair0598
      6 43 9 40 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0424.permutations pair_query0598.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0424 pair0598
        424 598 205 3 5 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0424 pair_query0598
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 40 43
        192 2 26 5 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0411 ordered_query2723
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 40 9 43
        13 3 3 5 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0442 ordered_query0646
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 9 40 6
        13 3 13 10 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2890 ordered_query2686
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 40 9 6
        192 2 14 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2921 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0424_0652 :
    rowColumnCheck integerGrams directData pair0424 652 = true := by
  apply row_decoded_column integerGrams directData pair0424 pair0652
    652 pair_query0652.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0424 pair0652
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0424 pair0652
      6 43 10 37 0
      0 0 0 0
      pair_query0424.permutations pair_query0652.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0424 pair0652
        424 652 205 3 5 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0424 pair_query0652
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 37 43
        64 1 32 7 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query2522
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1287 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 37 10 43
        141 3 2 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0439 ordered_query0713
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 10 37 6
        141 3 13 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query2891 ordered_query2485
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 37 10 6
        64 1 17 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query2918 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0702 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0424_0709 :
    rowColumnCheck integerGrams directData pair0424 709 = true := by
  apply row_decoded_column integerGrams directData pair0424 pair0709
    709 pair_query0709.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0424 pair0709
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0424 pair0709
      6 43 11 38 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0424.permutations pair_query0709.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0424 pair0709
        424 709 205 3 5 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0424 pair_query0709
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 38 43
        72 2 26 5 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0413 ordered_query2589
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0733 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 38 11 43
        133 3 3 5 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0440 ordered_query0780
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 11 38 6
        133 3 13 10 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2892 ordered_query2552
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 38 11 6
        72 2 14 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2919 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0415 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0424_0874 :
    rowColumnCheck integerGrams directData pair0424 874 = true := by
  apply row_decoded_column integerGrams directData pair0424 pair0874
    874 pair_query0874.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0424 pair0874
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0424 pair0874
      6 43 14 41 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0424.permutations pair_query0874.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0424 pair0874
        424 874 205 3 5 6 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0424 pair_query0874
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 41 43
        68 1 22 27 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query2790
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0907 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 14 43
        137 2 2 4 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0443 ordered_query0981
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 14 41 6
        137 2 13 11 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query2895 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 41 14 6
        68 1 37 32 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query2922 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1512 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0424_2120 :
    rowColumnCheck integerGrams directData pair0424 2120 = true := by
  apply row_decoded_column integerGrams directData pair0424 pair2120
    2120 pair_query2120.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0424 pair2120
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0424 pair2120
      6 43 49 62 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0424.permutations pair_query2120.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0424 pair2120
        424 2120 205 3 5 7 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0424 pair_query2120
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 62 43
        21 2 3 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0451 ordered_query4197
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 62 49 43
        216 3 6 14 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0464 ordered_query3326
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0122 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 49 62 6
        216 3 17 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query2930 ordered_query4160
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 62 49 6
        21 2 23 12 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query2943 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0656 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0424_2165 :
    rowColumnCheck integerGrams directData pair0424 2165 = true := by
  apply row_decoded_column integerGrams directData pair0424 pair2165
    2165 pair_query2165.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0424 pair2165
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0424 pair2165
      6 43 52 59 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query0424.permutations pair_query2165.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0424 pair2165
        424 2165 205 3 5 8 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0424 pair_query2165
        holo_map205 holo_dim3 holo_nums3
        entry_holo3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 52 59 43
        217 3 6 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0454 ordered_query3996
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 52 43
        20 2 3 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0461 ordered_query3527
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 52 59 6
        20 2 27 12 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query2933 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0768 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 43 59 52 6
        217 3 15 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query2940 ordered_query3490
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_0425_0425 :
    rowColumnCheck integerGrams directData pair0425 425 = true := by
  apply row_decoded_column integerGrams directData pair0425 pair0425
    425 pair_query0425.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0425 pair0425
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0425 pair0425
      6 44 6 44 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query0425.permutations pair_query0425.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0425 pair0425
        425 425 143 4 0 0 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query0425 pair_query0425
        holo_map143 holo_dim4 holo_nums4
        entry_holo4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 44 44
        0 0 6 44 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query2992
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0446 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 44 6 44
        143 4 0 0 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query0446 ordered_query0446
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 6 44 6
        143 4 5 5 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query2954 ordered_query2954
        mixed_map143 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 44 6 6
        0 0 44 6 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query2992 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_2954 (by decide +kernel))
  · exact scalar036_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0425_1076 :
    rowColumnCheck integerGrams directData pair0425 1076 = true := by
  apply row_decoded_column integerGrams directData pair0425 pair1076
    1076 pair_query1076.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0425 pair1076
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0425 pair1076
      6 44 18 41 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0425.permutations pair_query1076.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0425 pair1076
        425 1076 143 4 0 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0425 pair_query1076
        holo_map143 holo_dim4 holo_nums4
        entry_holo4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 41 44
        6 2 3 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0420 ordered_query2791
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 18 44
        137 2 2 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0443 ordered_query1250
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 18 41 6
        137 2 14 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2966 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0403 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 41 18 6
        6 2 14 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2989 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0404 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0425_1169 :
    rowColumnCheck integerGrams directData pair0425 1169 = true := by
  apply row_decoded_column integerGrams directData pair0425 pair1169
    1169 pair_query1169.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0425 pair1169
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0425 pair1169
      6 44 20 39 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0425.permutations pair_query1169.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0425 pair1169
        425 1169 143 4 0 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0425 pair_query1169
        holo_map143 holo_dim4 holo_nums4
        entry_holo4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 39 44
        138 2 2 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0422 ordered_query2657
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 20 44
        5 2 3 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0441 ordered_query1384
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 20 39 6
        5 2 14 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2968 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0404 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 44 39 20 6
        138 2 14 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query2987 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0403 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0426_0426 :
    rowColumnCheck integerGrams directData pair0426 426 = true := by
  apply row_decoded_column integerGrams directData pair0426 pair0426
    426 pair_query0426.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0426 pair0426
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0426 pair0426
      6 45 6 45 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query0426.permutations pair_query0426.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0426 pair0426
        426 426 175 4 0 0 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query0426 pair_query0426
        holo_map175 holo_dim4 holo_nums4
        entry_holo4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 45 45
        0 0 6 45 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query3060
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0447 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 45 6 45
        175 4 0 0 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query0447 ordered_query0447
        mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 6 45 6
        175 4 5 5 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3021 ordered_query3021
        mixed_map175 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 45 6 6
        0 0 45 6 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query3060 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3021 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_0426_1391 :
    rowColumnCheck integerGrams directData pair0426 1391 = true := by
  apply row_decoded_column integerGrams directData pair0426 pair1391
    1391 pair_query1391.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0426 pair1391
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0426 pair1391
      6 45 25 41 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0426.permutations pair_query1391.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0426 pair1391
        426 1391 175 4 0 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0426 pair_query1391
        holo_map175 holo_dim4 holo_nums4
        entry_holo4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 41 45
        38 2 3 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0427 ordered_query2792
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 25 45
        137 2 2 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0443 ordered_query1720
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 25 41 6
        137 2 15 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3040 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0431 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 41 25 6
        38 2 14 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3056 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0404 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0426_1470 :
    rowColumnCheck integerGrams directData pair0426 1470 = true := by
  apply row_decoded_column integerGrams directData pair0426 pair1470
    1470 pair_query1470.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0426 pair1470
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0426 pair1470
      6 45 27 39 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0426.permutations pair_query1470.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0426 pair1470
        426 1470 175 4 0 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0426 pair_query1470
        holo_map175 holo_dim4 holo_nums4
        entry_holo4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 39 45
        170 2 2 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0429 ordered_query2658
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 27 45
        5 2 3 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0441 ordered_query1854
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 27 39 6
        5 2 15 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3042 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 45 39 27 6
        170 2 14 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3054 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0403 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0427_0427 :
    rowColumnCheck integerGrams directData pair0427 427 = true := by
  apply row_decoded_column integerGrams directData pair0427 pair0427
    427 pair_query0427.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0427 pair0427
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0427 pair0427
      6 46 6 46 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query0427.permutations pair_query0427.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0427 pair0427
        427 427 173 4 0 0 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query0427 pair_query0427
        holo_map173 holo_dim4 holo_nums4
        entry_holo4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 46 46
        0 0 6 46 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query3128
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0448 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 46 6 46
        173 4 0 0 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query0448 ordered_query0448
        mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 6 46 6
        173 4 5 5 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3088 ordered_query3088
        mixed_map173 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 46 6 6
        0 0 46 6 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query3128 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3088 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_0427_1657 :
    rowColumnCheck integerGrams directData pair0427 1657 = true := by
  apply row_decoded_column integerGrams directData pair0427 pair1657
    1657 pair_query1657.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0427 pair1657
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0427 pair1657
      6 46 32 41 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0427.permutations pair_query1657.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0427 pair1657
        427 1657 173 4 0 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0427 pair_query1657
        holo_map173 holo_dim4 holo_nums4
        entry_holo4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 41 46
        36 2 3 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0434 ordered_query2793
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 32 46
        137 2 2 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0443 ordered_query2190
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 32 41 6
        137 2 16 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3114 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0459 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 41 32 6
        36 2 14 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3123 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0404 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0427_1722 :
    rowColumnCheck integerGrams directData pair0427 1722 = true := by
  apply row_decoded_column integerGrams directData pair0427 pair1722
    1722 pair_query1722.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0427 pair1722
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0427 pair1722
      6 46 34 39 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0427.permutations pair_query1722.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0427 pair1722
        427 1722 173 4 0 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0427 pair_query1722
        holo_map173 holo_dim4 holo_nums4
        entry_holo4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 39 46
        168 2 2 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0436 ordered_query2659
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 34 46
        5 2 3 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0441 ordered_query2324
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 34 39 6
        5 2 16 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3116 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0460 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 46 39 34 6
        168 2 14 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3121 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0403 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0428_0182 :
    rowColumnCheck integerGrams directData pair0428 182 = true := by
  apply row_decoded_column integerGrams directData pair0428 pair0182
    182 pair_query0182.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0428 pair0182
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0428 pair0182
      6 47 2 51 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0428.permutations pair_query0182.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0428 pair0182
        428 182 157 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0428 pair_query0182
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 51 47
        4 1 12 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0404 ordered_query3464
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0498 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 2 47
        153 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0453 ordered_query0181
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 2 51 6
        153 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3151 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 51 2 6
        4 1 8 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3200 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0322 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0428_0307 :
    rowColumnCheck integerGrams directData pair0428 307 = true := by
  apply row_decoded_column integerGrams directData pair0428 pair0307
    307 pair_query0307.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0428 pair0307
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0428 pair0307
      6 47 4 49 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0428.permutations pair_query0307.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0428 pair0307
        428 307 157 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0428 pair_query0307
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 49 47
        136 1 11 18 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0406 ordered_query3330
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 4 47
        21 2 3 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0451 ordered_query0315
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 4 49 6
        21 2 10 12 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3153 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 49 4 6
        136 1 8 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3198 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0321 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0428_0370 :
    rowColumnCheck integerGrams directData pair0428 370 = true := by
  apply row_decoded_column integerGrams directData pair0428 pair0370
    370 pair_query0370.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0428 pair0370
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0428 pair0370
      6 47 5 50 0
      0 0 0 0
      pair_query0428.permutations pair_query0370.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0428 pair0370
        428 370 157 3 2 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0428 pair_query0370
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 50 47
        128 1 21 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query3397
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0858 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 50 5 47
        29 3 3 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0452 ordered_query0382
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 5 50 6
        29 3 7 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3154 ordered_query3356
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 50 5 6
        128 1 8 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3199 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0351 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0428_0428 :
    rowColumnCheck integerGrams directData pair0428 428 = true := by
  apply row_decoded_column integerGrams directData pair0428 pair0428
    428 pair_query0428.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0428 pair0428
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0428 pair0428
      6 47 6 47 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query0428.permutations pair_query0428.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0428 pair0428
        428 428 157 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0428 pair_query0428
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 47 47
        0 0 6 47 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0408 ordered_query3196
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0449 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 47 6 47
        157 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query0449 ordered_query0449
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 6 47 6
        157 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query3155 ordered_query3155
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 47 6 6
        0 0 47 6 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3196 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3155 (by decide +kernel))
  · exact scalar036_03

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0428_0489 :
    rowColumnCheck integerGrams directData pair0428 489 = true := by
  apply row_decoded_column integerGrams directData pair0428 pair0489
    489 pair_query0489.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0428 pair0489
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0428 pair0489
      6 47 7 48 0
      0 0 0 0
      pair_query0428.permutations pair_query0489.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0428 pair0489
        428 489 157 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0428 pair_query0489
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 48 47
        8 1 21 18 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query3263
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0858 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 48 7 47
        149 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0450 ordered_query0516
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 7 48 6
        149 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3156 ordered_query3222
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 48 7 6
        8 1 8 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3197 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0351 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0428_0668 :
    rowColumnCheck integerGrams directData pair0428 668 = true := by
  apply row_decoded_column integerGrams directData pair0428 pair0668
    668 pair_query0668.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0428 pair0668
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0428 pair0668
      6 47 10 53 0
      0 0 0 0
      pair_query0428.permutations pair_query0668.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0428 pair0668
        428 668 157 3 2 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0428 pair_query0668
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 53 47
        64 1 32 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query3598
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 53 10 47
        221 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0455 ordered_query0717
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 10 53 6
        221 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3159 ordered_query3557
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 53 10 6
        64 1 8 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3202 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0342 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0428_0885 :
    rowColumnCheck integerGrams directData pair0428 885 = true := by
  apply row_decoded_column integerGrams directData pair0428 pair0885
    885 pair_query0885.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0428 pair0885
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0428 pair0885
      6 47 14 52 0
      0 0 0 0
      pair_query0428.permutations pair_query0885.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0428 pair0885
        428 885 157 3 2 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0428 pair_query0885
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 52 47
        68 1 22 18 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query3531
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0898 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 52 14 47
        217 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0454 ordered_query0985
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 14 52 6
        217 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3163 ordered_query3490
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 52 14 6
        68 1 8 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3201 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0352 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0428_1894 :
    rowColumnCheck integerGrams directData pair0428 1894 = true := by
  apply row_decoded_column integerGrams directData pair0428 pair1894
    1894 pair_query1894.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0428 pair1894
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0428 pair1894
      6 47 39 61 0
      0 0 0 0
      pair_query0428.permutations pair_query1894.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0428 pair1894
        428 1894 157 3 2 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0428 pair_query1894
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 61 47
        5 2 3 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0441 ordered_query4134
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 61 39 47
        152 2 2 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0463 ordered_query2660
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 39 61 6
        152 2 20 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3188 ordered_query4093
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 61 39 6
        5 2 20 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3210 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0572 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0428_1945 :
    rowColumnCheck integerGrams directData pair0428 1945 = true := by
  apply row_decoded_column integerGrams directData pair0428 pair1945
    1945 pair_query1945.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0428 pair1945
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0428 pair1945
      6 47 41 59 0
      0 0 0 0
      pair_query0428.permutations pair_query1945.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0428 pair1945
        428 1945 157 3 2 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0428 pair_query1945
        holo_map157 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 59 47
        137 2 2 25 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0443 ordered_query4000
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0081 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 41 47
        20 2 3 25 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0461 ordered_query2794
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 41 59 6
        20 2 20 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3190 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0572 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 47 59 41 6
        137 2 20 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3208 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0571 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0429_0246 :
    rowColumnCheck integerGrams directData pair0429 246 = true := by
  apply row_decoded_column integerGrams directData pair0429 pair0246
    246 pair_query0246.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0429 pair0246
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0429 pair0246
      6 48 3 51 0
      0 0 0 0
      pair_query0429.permutations pair_query0246.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0429 pair0246
        429 246 149 3 3 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0429 pair_query0246
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 51 48
        12 2 18 15 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0405 ordered_query3465
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0519 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 3 48
        153 2 2 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0453 ordered_query0249
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 3 51 6
        153 2 18 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3219 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 51 3 6
        12 2 6 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3267 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0177 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0429_0308 :
    rowColumnCheck integerGrams directData pair0429 308 = true := by
  apply row_decoded_column integerGrams directData pair0429 pair0308
    308 pair_query0308.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0429 pair0308
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0429 pair0308
      6 48 4 50 0
      0 0 0 0
      pair_query0429.permutations pair_query0308.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0429 pair0308
        429 308 149 3 3 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0429 pair_query0308
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 50 48
        136 1 11 38 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query3398
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0478 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 50 4 48
        29 3 3 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0452 ordered_query0316
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 4 50 6
        29 3 8 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3220 ordered_query3356
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 50 4 6
        136 1 28 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3266 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1121 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0429_0369 :
    rowColumnCheck integerGrams directData pair0429 369 = true := by
  apply row_decoded_column integerGrams directData pair0429 pair0369
    369 pair_query0369.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0429 pair0369
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0429 pair0369
      6 48 5 49 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0429.permutations pair_query0369.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0429 pair0369
        429 369 149 3 3 4 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0429 pair_query0369
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 49 48
        128 1 21 28 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query3331
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0868 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 5 48
        21 2 3 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0451 ordered_query0383
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 5 49 6
        21 2 11 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3221 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 49 5 6
        128 1 38 31 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3265 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1551 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0429_0429 :
    rowColumnCheck integerGrams directData pair0429 429 = true := by
  apply row_decoded_column integerGrams directData pair0429 pair0429
    429 pair_query0429.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0429 pair0429
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0429 pair0429
      6 48 6 48 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0429.permutations pair_query0429.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0429 pair0429
        429 429 149 3 3 3 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0429 pair_query0429
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 48 48
        0 0 6 48 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query3264
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0450 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 48 6 48
        149 3 3 3 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0450 ordered_query0450
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 6 48 6
        149 3 10 10 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3222 ordered_query3222
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 48 6 6
        0 0 48 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3264 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3222 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0429_0488 :
    rowColumnCheck integerGrams directData pair0429 488 = true := by
  apply row_decoded_column integerGrams directData pair0429 pair0488
    488 pair_query0488.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0429 pair0488
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0429 pair0488
      6 48 7 47 0
      0 0 0 0
      pair_query0429.permutations pair_query0488.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0429 pair0488
        429 488 149 3 3 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0429 pair_query0488
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 47 48
        8 1 21 8 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query3197
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0848 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 47 7 48
        157 3 2 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0449 ordered_query0517
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 7 47 6
        157 3 9 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3223 ordered_query3155
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 47 7 6
        8 1 18 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3263 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0751 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0429_0724 :
    rowColumnCheck integerGrams directData pair0429 724 = true := by
  apply row_decoded_column integerGrams directData pair0429 pair0724
    724 pair_query0724.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0429 pair0724
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0429 pair0724
      6 48 11 53 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0429.permutations pair_query0724.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0429 pair0724
        429 724 149 3 3 5 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0429 pair_query0724
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 53 48
        72 2 26 15 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0413 ordered_query3599
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0743 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 53 11 48
        221 3 5 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0455 ordered_query0785
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 11 53 6
        221 3 9 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3227 ordered_query3557
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 53 11 6
        72 2 6 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3269 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0191 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0429_0937 :
    rowColumnCheck integerGrams directData pair0429 937 = true := by
  apply row_decoded_column integerGrams directData pair0429 pair0937
    937 pair_query0937.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0429 pair0937
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0429 pair0937
      6 48 15 52 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0429.permutations pair_query0937.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0429 pair0937
        429 937 149 3 3 6 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0429 pair_query0937
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 52 48
        76 2 22 15 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0417 ordered_query3532
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0631 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 52 15 48
        217 3 6 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0454 ordered_query1053
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 15 52 6
        217 3 9 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3231 ordered_query3490
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 52 15 6
        76 2 6 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3268 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0195 (by decide +kernel))
  · exact scalar056_06

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0429_1921 :
    rowColumnCheck integerGrams directData pair0429 1921 = true := by
  apply row_decoded_column integerGrams directData pair0429 pair1921
    1921 pair_query1921.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0429 pair1921
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0429 pair1921
      6 48 40 61 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0429.permutations pair_query1921.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0429 pair1921
        429 1921 149 3 3 7 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0429 pair_query1921
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 40 61 48
        13 3 3 17 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0442 ordered_query4135
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 61 40 48
        152 2 2 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0463 ordered_query2728
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 40 61 6
        152 2 22 11 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3256 ordered_query4093
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0627 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 61 40 6
        13 3 14 10 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3277 ordered_query2686
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_0429_1946 :
    rowColumnCheck integerGrams directData pair0429 1946 = true := by
  apply row_decoded_column integerGrams directData pair0429 pair1946
    1946 pair_query1946.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0429 pair1946
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0429 pair1946
      6 48 41 60 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0429.permutations pair_query1946.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0429 pair1946
        429 1946 149 3 3 8 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0429 pair_query1946
        holo_map149 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 60 48
        137 2 2 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0443 ordered_query4068
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0083 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 60 41 48
        28 3 3 17 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0462 ordered_query2795
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 41 60 6
        28 3 14 10 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3257 ordered_query4026
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 48 60 41 6
        137 2 22 11 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3276 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0627 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0430_0051 :
    rowColumnCheck integerGrams directData pair0430 51 = true := by
  apply row_decoded_column integerGrams directData pair0430 pair0051
    51 pair_query0051.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0430 pair0051
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0430 pair0051
      6 49 0 51 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0430.permutations pair_query0051.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0430 pair0051
        430 51 21 2 3 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0430 pair_query0051
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 51 49
        140 2 17 15 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0402 ordered_query3466
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0491 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 0 49
        153 2 2 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0453 ordered_query0049
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 0 51 6
        153 2 17 11 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3283 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 51 0 6
        140 2 6 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3334 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0168 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0430_0305 :
    rowColumnCheck integerGrams directData pair0430 305 = true := by
  apply row_decoded_column integerGrams directData pair0430 pair0305
    305 pair_query0305.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0430 pair0305
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0430 pair0305
      6 49 4 47 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0430.permutations pair_query0305.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0430 pair0305
        430 305 21 2 3 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0430 pair_query0305
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 47 49
        136 1 11 8 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query3198
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0448 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 47 4 49
        157 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0449 ordered_query0317
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 4 47 6
        157 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3287 ordered_query3155
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 47 4 6
        136 1 18 1 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3330 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0721 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0430_0368 :
    rowColumnCheck integerGrams directData pair0430 368 = true := by
  apply row_decoded_column integerGrams directData pair0430 pair0368
    368 pair_query0368.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0430 pair0368
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0430 pair0368
      6 49 5 48 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0430.permutations pair_query0368.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0430 pair0368
        430 368 21 2 3 2 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0430 pair_query0368
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 48 49
        128 1 21 38 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0407 ordered_query3265
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0878 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 48 5 49
        149 3 3 4 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0450 ordered_query0384
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 5 48 6
        149 3 9 10 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3288 ordered_query3222
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 48 5 6
        128 1 28 31 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3331 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1151 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0430_0430 :
    rowColumnCheck integerGrams directData pair0430 430 = true := by
  apply row_decoded_column integerGrams directData pair0430 pair0430
    430 pair_query0430.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0430 pair0430
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0430 pair0430
      6 49 6 49 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0430.permutations pair_query0430.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0430 pair0430
        430 430 21 2 3 3 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0430 pair_query0430
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 49 49
        0 0 6 49 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query3332
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0451 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 6 49
        21 2 3 3 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query0451 ordered_query0451
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 6 49 6
        21 2 12 12 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3289 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 49 6 6
        0 0 49 6 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3332 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3289 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0430_0491 :
    rowColumnCheck integerGrams directData pair0430 491 = true := by
  apply row_decoded_column integerGrams directData pair0430 pair0491
    491 pair_query0491.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0430 pair0491
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0430 pair0491
      6 49 7 50 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0430.permutations pair_query0491.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0430 pair0491
        430 491 21 2 3 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0430 pair_query0491
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 50 49
        8 1 21 38 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0409 ordered_query3399
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0878 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 50 7 49
        29 3 3 4 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0452 ordered_query0518
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 7 50 6
        29 3 9 10 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3290 ordered_query3356
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 50 7 6
        8 1 28 31 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3333 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1151 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0430_0553 :
    rowColumnCheck integerGrams directData pair0430 553 = true := by
  apply row_decoded_column integerGrams directData pair0430 pair0553
    553 pair_query0553.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0430 pair0553
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0430 pair0553
      6 49 8 53 0
      0 0 0 0
      pair_query0430.permutations pair_query0553.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0430 pair0553
        430 553 21 2 3 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0430 pair_query0553
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 53 49
        200 2 25 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0410 ordered_query3600
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0715 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 53 8 49
        221 3 5 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0455 ordered_query0585
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 8 53 6
        221 3 8 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3291 ordered_query3557
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 53 8 6
        200 2 6 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3336 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0188 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0430_0778 :
    rowColumnCheck integerGrams directData pair0430 778 = true := by
  apply row_decoded_column integerGrams directData pair0430 pair0778
    778 pair_query0778.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0430 pair0778
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0430 pair0778
      6 49 12 52 0
      0 0 0 0
      pair_query0430.permutations pair_query0778.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0430 pair0778
        430 778 21 2 3 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0430 pair_query0778
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 52 49
        204 2 21 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0414 ordered_query3533
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0603 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 52 12 49
        217 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0454 ordered_query0853
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 12 52 6
        217 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3295 ordered_query3490
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 52 12 6
        204 2 6 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3335 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0192 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0430_1184 :
    rowColumnCheck integerGrams directData pair0430 1184 = true := by
  apply row_decoded_column integerGrams directData pair0430 pair1184
    1184 pair_query1184.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0430 pair1184
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0430 pair1184
      6 49 20 54 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0430.permutations pair_query1184.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0430 pair1184
        430 1184 21 2 3 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0430 pair_query1184
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 54 49
        138 2 2 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0422 ordered_query3667
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 54 20 49
        159 4 0 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0456 ordered_query1389
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 20 54 6
        159 4 3 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3303 ordered_query3624
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 54 20 6
        138 2 6 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3337 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0179 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0430_1486 :
    rowColumnCheck integerGrams directData pair0430 1486 = true := by
  apply row_decoded_column integerGrams directData pair0430 pair1486
    1486 pair_query1486.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0430 pair1486
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0430 pair1486
      6 49 27 55 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0430.permutations pair_query1486.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0430 pair1486
        430 1486 21 2 3 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0430 pair_query1486
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 55 49
        170 2 2 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0429 ordered_query3734
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 55 27 49
        191 4 0 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0457 ordered_query1858
        mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 27 55 6
        191 4 3 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3310 ordered_query3691
        mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 55 27 6
        170 2 6 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3338 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0179 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0430_1739 :
    rowColumnCheck integerGrams directData pair0430 1739 = true := by
  apply row_decoded_column integerGrams directData pair0430 pair1739
    1739 pair_query1739.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0430 pair1739
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0430 pair1739
      6 49 34 56 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0430.permutations pair_query1739.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0430 pair1739
        430 1739 21 2 3 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0430 pair_query1739
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 56 49
        168 2 2 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0436 ordered_query3801
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 56 34 49
        189 4 0 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0458 ordered_query2327
        mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 34 56 6
        189 4 3 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3317 ordered_query3758
        mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 56 34 6
        168 2 6 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3339 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0179 (by decide +kernel))
  · exact scalar063_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0430_1837 :
    rowColumnCheck integerGrams directData pair0430 1837 = true := by
  apply row_decoded_column integerGrams directData pair0430 pair1837
    1837 pair_query1837.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0430 pair1837
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0430 pair1837
      6 49 37 61 0
      0 0 0 0
      pair_query0430.permutations pair_query1837.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0430 pair1837
        430 1837 21 2 3 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0430 pair_query1837
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 37 61 49
        141 3 2 17 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0439 ordered_query4136
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 61 37 49
        152 2 2 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0463 ordered_query2528
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 37 61 6
        152 2 21 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3320 ordered_query4093
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0599 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 61 37 6
        141 3 14 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3344 ordered_query2485
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0430_1943 :
    rowColumnCheck integerGrams directData pair0430 1943 = true := by
  apply row_decoded_column integerGrams directData pair0430 pair1943
    1943 pair_query1943.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0430 pair1943
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0430 pair1943
      6 49 41 57 0
      0 0 0 0
      pair_query0430.permutations pair_query1943.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0430 pair1943
        430 1943 21 2 3 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0430 pair_query1943
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 57 49
        137 2 2 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0443 ordered_query3868
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0080 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 57 41 49
        156 3 2 17 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0459 ordered_query2796
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 41 57 6
        156 3 14 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3324 ordered_query3825
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0259 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 57 41 6
        137 2 21 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3340 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0599 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0430_1974 :
    rowColumnCheck integerGrams directData pair0430 1974 = true := by
  apply row_decoded_column integerGrams directData pair0430 pair1974
    1974 pair_query1974.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0430 pair1974
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0430 pair1974
      6 49 42 63 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0430.permutations pair_query1974.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0430 pair1974
        430 1974 21 2 3 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0430 pair_query1974
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 42 63 49
        201 3 6 17 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0444 ordered_query4270
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 63 42 49
        220 3 5 17 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0465 ordered_query2863
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 42 63 6
        220 3 14 13 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3325 ordered_query4227
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 63 42 6
        201 3 14 12 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3346 ordered_query2820
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0264 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0430_1997 :
    rowColumnCheck integerGrams directData pair0430 1997 = true := by
  apply row_decoded_column integerGrams directData pair0430 pair1997
    1997 pair_query1997.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0430 pair1997
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0430 pair1997
      6 49 43 62 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0430.permutations pair_query1997.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0430 pair1997
        430 1997 21 2 3 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0430 pair_query1997
        holo_map021 holo_dim2 holo_nums2
        entry_holo2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 43 62 49
        205 3 5 17 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0445 ordered_query4203
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 62 43 49
        216 3 6 17 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0464 ordered_query2930
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0125 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 43 62 6
        216 3 14 12 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3326 ordered_query4160
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0264 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 49 62 43 6
        205 3 14 13 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3345 ordered_query2887
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0265 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0431_0117 :
    rowColumnCheck integerGrams directData pair0431 117 = true := by
  apply row_decoded_column integerGrams directData pair0431 pair0117
    117 pair_query0117.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0431 pair0117
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0431 pair0117
      6 50 1 51 0
      0 0 0 0
      pair_query0431.permutations pair_query0117.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0431 pair0117
        431 117 29 3 3 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0431 pair_query0117
        holo_map029 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 51 50
        132 2 18 15 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0403 ordered_query3467
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0519 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 1 50
        153 2 2 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0453 ordered_query0117
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 1 51 6
        153 2 19 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3351 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0543 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 51 1 6
        132 2 6 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3401 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0177 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0431_0306 :
    rowColumnCheck integerGrams directData pair0431 306 = true := by
  apply row_decoded_column integerGrams directData pair0431 pair0306
    306 pair_query0306.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0431 pair0306
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0431 pair0306
      6 50 4 48 0
      0 0 0 0
      pair_query0431.permutations pair_query0306.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0431 pair0306
        431 306 29 3 3 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0431 pair_query0306
        holo_map029 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 48 50
        136 1 11 28 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query3266
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0468 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 48 4 50
        149 3 3 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0450 ordered_query0318
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 4 48 6
        149 3 8 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3354 ordered_query3222
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 48 4 6
        136 1 38 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3398 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1521 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0431_0367 :
    rowColumnCheck integerGrams directData pair0431 367 = true := by
  apply row_decoded_column integerGrams directData pair0431 pair0367
    367 pair_query0367.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0431 pair0367
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0431 pair0367
      6 50 5 47 0
      0 0 0 0
      pair_query0431.permutations pair_query0367.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0431 pair0367
        431 367 29 3 3 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0431 pair_query0367
        holo_map029 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 47 50
        128 1 21 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query3199
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0848 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 47 5 50
        157 3 2 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0449 ordered_query0385
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 5 47 6
        157 3 10 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3355 ordered_query3155
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 47 5 6
        128 1 18 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3397 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0751 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0431_0431 :
    rowColumnCheck integerGrams directData pair0431 431 = true := by
  apply row_decoded_column integerGrams directData pair0431 pair0431
    431 pair_query0431.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0431 pair0431
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0431 pair0431
      6 50 6 50 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0431.permutations pair_query0431.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0431 pair0431
        431 431 29 3 3 3 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0431 pair_query0431
        holo_map029 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 50 50
        0 0 6 50 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query3400
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0452 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 50 6 50
        29 3 3 3 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0452 ordered_query0452
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 6 50 6
        29 3 10 10 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3356 ordered_query3356
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 50 6 6
        0 0 50 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3400 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3356 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0431_0490 :
    rowColumnCheck integerGrams directData pair0431 490 = true := by
  apply row_decoded_column integerGrams directData pair0431 pair0490
    490 pair_query0490.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0431 pair0490
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0431 pair0490
      6 50 7 49 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0431.permutations pair_query0490.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0431 pair0490
        431 490 29 3 3 4 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0431 pair_query0490
        holo_map029 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 49 50
        8 1 21 28 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query3333
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0868 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 7 50
        21 2 3 4 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0451 ordered_query0519
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 7 49 6
        21 2 13 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3357 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0376 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 49 7 6
        8 1 38 31 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3399 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1551 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0431_0611 :
    rowColumnCheck integerGrams directData pair0431 611 = true := by
  apply row_decoded_column integerGrams directData pair0431 pair0611
    611 pair_query0611.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0431 pair0611
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0431 pair0611
      6 50 9 53 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0431.permutations pair_query0611.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0431 pair0611
        431 611 29 3 3 5 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0431 pair_query0611
        holo_map029 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 53 50
        192 2 26 15 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0411 ordered_query3601
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0743 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 53 9 50
        221 3 5 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0455 ordered_query0653
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 9 53 6
        221 3 10 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3359 ordered_query3557
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 53 9 6
        192 2 6 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3403 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0191 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0431_0832 :
    rowColumnCheck integerGrams directData pair0431 832 = true := by
  apply row_decoded_column integerGrams directData pair0431 pair0832
    832 pair_query0832.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0431 pair0832
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0431 pair0832
      6 50 13 52 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0431.permutations pair_query0832.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0431 pair0832
        431 832 29 3 3 6 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0431 pair_query0832
        holo_map029 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 52 50
        196 2 22 15 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0415 ordered_query3534
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0631 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 52 13 50
        217 3 6 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0454 ordered_query0921
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 13 52 6
        217 3 10 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3363 ordered_query3490
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 52 13 6
        196 2 6 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3402 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0195 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0431_1866 :
    rowColumnCheck integerGrams directData pair0431 1866 = true := by
  apply row_decoded_column integerGrams directData pair0431 pair1866
    1866 pair_query1866.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0431 pair1866
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0431 pair1866
      6 50 38 61 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query0431.permutations pair_query1866.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0431 pair1866
        431 1866 29 3 3 7 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0431 pair_query1866
        holo_map029 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 38 61 50
        133 3 3 17 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0440 ordered_query4137
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 61 38 50
        152 2 2 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0463 ordered_query2596
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 38 61 6
        152 2 23 11 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3388 ordered_query4093
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0655 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 61 38 6
        133 3 14 10 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3411 ordered_query2552
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
  · exact scalar056_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0431_1944 :
    rowColumnCheck integerGrams directData pair0431 1944 = true := by
  apply row_decoded_column integerGrams directData pair0431 pair1944
    1944 pair_query1944.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0431 pair1944
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0431 pair1944
      6 50 41 58 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0431.permutations pair_query1944.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0431 pair1944
        431 1944 29 3 3 8 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0431 pair_query1944
        holo_map029 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 58 50
        137 2 2 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0443 ordered_query3936
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0082 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 58 41 50
        148 3 3 17 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0460 ordered_query2797
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0071 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 41 58 6
        148 3 14 10 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3391 ordered_query3892
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0262 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 50 58 41 6
        137 2 23 11 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3408 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0655 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0432_0049 :
    rowColumnCheck integerGrams directData pair0432 49 = true := by
  apply row_decoded_column integerGrams directData pair0432 pair0049
    49 pair_query0049.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0432 pair0049
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0432 pair0049
      6 51 0 49 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0432.permutations pair_query0049.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0432 pair0049
        432 49 153 2 2 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0432 pair_query0049
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 49 51
        140 2 17 6 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0402 ordered_query3334
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0482 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 0 51
        21 2 3 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0451 ordered_query0051
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 0 49 6
        21 2 17 12 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3417 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0488 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 49 0 6
        140 2 15 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query3466 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0420 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0432_0116 :
    rowColumnCheck integerGrams directData pair0432 116 = true := by
  apply row_decoded_column integerGrams directData pair0432 pair0116
    116 pair_query0116.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0432 pair0116
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0432 pair0116
      6 51 1 50 0
      0 0 0 0
      pair_query0432.permutations pair_query0116.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0432 pair0116
        432 116 153 2 2 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0432 pair_query0116
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 50 51
        132 2 18 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0403 ordered_query3401
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0510 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 50 1 51
        29 3 3 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0452 ordered_query0118
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 1 50 6
        29 3 11 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3418 ordered_query3356
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 50 1 6
        132 2 15 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3467 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0429 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0432_0178 :
    rowColumnCheck integerGrams directData pair0432 178 = true := by
  apply row_decoded_column integerGrams directData pair0432 pair0178
    178 pair_query0178.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0432 pair0178
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0432 pair0178
      6 51 2 47 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0432.permutations pair_query0178.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0432 pair0178
        432 178 153 2 2 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0432 pair_query0178
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 47 51
        4 1 12 8 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query3200
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0488 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 47 2 51
        157 3 2 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0449 ordered_query0185
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 2 47 6
        157 3 11 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3419 ordered_query3155
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 47 2 6
        4 1 18 2 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query3464 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0722 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0432_0243 :
    rowColumnCheck integerGrams directData pair0432 243 = true := by
  apply row_decoded_column integerGrams directData pair0432 pair0243
    243 pair_query0243.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0432 pair0243
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0432 pair0243
      6 51 3 48 0
      0 0 0 0
      pair_query0432.permutations pair_query0243.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0432 pair0243
        432 243 153 2 2 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0432 pair_query0243
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 48 51
        12 2 18 6 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0405 ordered_query3267
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0510 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 48 3 51
        149 3 3 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0450 ordered_query0252
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 3 48 6
        149 3 11 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3420 ordered_query3222
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 48 3 6
        12 2 15 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3465 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0429 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0432_0432 :
    rowColumnCheck integerGrams directData pair0432 432 = true := by
  apply row_decoded_column integerGrams directData pair0432 pair0432
    432 pair_query0432.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0432 pair0432
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0432 pair0432
      6 51 6 51 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0432.permutations pair_query0432.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0432 pair0432
        432 432 153 2 2 2 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0432 pair_query0432
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 51 51
        0 0 6 51 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query3468
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0453 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 6 51
        153 2 2 2 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query0453 ordered_query0453
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 6 51 6
        153 2 11 11 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3423 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 51 6 6
        0 0 51 6 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query3468 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3423 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0432_0667 :
    rowColumnCheck integerGrams directData pair0432 667 = true := by
  apply row_decoded_column integerGrams directData pair0432 pair0667
    667 pair_query0667.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0432 pair0667
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0432 pair0667
      6 51 10 52 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0432.permutations pair_query0667.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0432 pair0667
        432 667 153 2 2 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0432 pair_query0667
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 52 51
        64 1 32 28 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0412 ordered_query3535
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1308 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 52 10 51
        217 3 6 5 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0454 ordered_query0721
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 10 52 6
        217 3 13 12 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3427 ordered_query3490
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 52 10 6
        64 1 38 22 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3469 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1542 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0432_0886 :
    rowColumnCheck integerGrams directData pair0432 886 = true := by
  apply row_decoded_column integerGrams directData pair0432 pair0886
    886 pair_query0886.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0432 pair0886
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0432 pair0886
      6 51 14 53 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0432.permutations pair_query0886.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0432 pair0886
        432 886 153 2 2 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0432 pair_query0886
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 53 51
        68 1 22 38 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0416 ordered_query3602
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0918 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 53 14 51
        221 3 5 6 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0455 ordered_query0989
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 14 53 6
        221 3 12 13 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3431 ordered_query3557
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 53 14 6
        68 1 28 32 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query3470 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1152 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0432_1089 :
    rowColumnCheck integerGrams directData pair0432 1089 = true := by
  apply row_decoded_column integerGrams directData pair0432 pair1089
    1089 pair_query1089.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0432 pair1089
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0432 pair1089
      6 51 18 54 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0432.permutations pair_query1089.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0432 pair1089
        432 1089 153 2 2 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0432 pair_query1089
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 54 51
        6 2 3 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0420 ordered_query3669
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 54 18 51
        159 4 0 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0456 ordered_query1257
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 18 54 6
        159 4 4 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3435 ordered_query3624
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 54 18 6
        6 2 6 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3471 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0180 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0432_1405 :
    rowColumnCheck integerGrams directData pair0432 1405 = true := by
  apply row_decoded_column integerGrams directData pair0432 pair1405
    1405 pair_query1405.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0432 pair1405
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0432 pair1405
      6 51 25 55 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0432.permutations pair_query1405.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0432 pair1405
        432 1405 153 2 2 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0432 pair_query1405
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 55 51
        38 2 3 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0427 ordered_query3736
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 55 25 51
        191 4 0 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0457 ordered_query1726
        mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 25 55 6
        191 4 4 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3442 ordered_query3691
        mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 55 25 6
        38 2 6 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3472 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0180 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0432_1672 :
    rowColumnCheck integerGrams directData pair0432 1672 = true := by
  apply row_decoded_column integerGrams directData pair0432 pair1672
    1672 pair_query1672.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0432 pair1672
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0432 pair1672
      6 51 32 56 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0432.permutations pair_query1672.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0432 pair1672
        432 1672 153 2 2 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0432 pair_query1672
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 56 51
        36 2 3 15 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0434 ordered_query3803
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0099 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 56 32 51
        189 4 0 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0458 ordered_query2195
        mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 32 56 6
        189 4 4 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3449 ordered_query3758
        mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 56 32 6
        36 2 6 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query3473 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0180 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0432_1835 :
    rowColumnCheck integerGrams directData pair0432 1835 = true := by
  apply row_decoded_column integerGrams directData pair0432 pair1835
    1835 pair_query1835.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0432 pair1835
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0432 pair1835
      6 51 37 59 0
      0 0 0 0
      pair_query0432.permutations pair_query1835.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0432 pair1835
        432 1835 153 2 2 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0432 pair_query1835
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 37 59 51
        141 3 2 16 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0439 ordered_query4004
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 37 51
        20 2 3 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0461 ordered_query2530
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 37 59 6
        20 2 21 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3454 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0600 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 59 37 6
        141 3 15 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3476 ordered_query2485
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0277 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0432_1865 :
    rowColumnCheck integerGrams directData pair0432 1865 = true := by
  apply row_decoded_column integerGrams directData pair0432 pair1865
    1865 pair_query1865.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0432 pair1865
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0432 pair1865
      6 51 38 60 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0432.permutations pair_query1865.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0432 pair1865
        432 1865 153 2 2 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0432 pair_query1865
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 38 60 51
        133 3 3 16 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0440 ordered_query4071
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 60 38 51
        28 3 3 16 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0462 ordered_query2597
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 38 60 6
        28 3 15 10 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3455 ordered_query4026
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 60 38 6
        133 3 15 10 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3477 ordered_query2552
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0432_1890 :
    rowColumnCheck integerGrams directData pair0432 1890 = true := by
  apply row_decoded_column integerGrams directData pair0432 pair1890
    1890 pair_query1890.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0432 pair1890
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0432 pair1890
      6 51 39 57 0
      0 0 0 0
      pair_query0432.permutations pair_query1890.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0432 pair1890
        432 1890 153 2 2 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0432 pair_query1890
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 57 51
        5 2 3 24 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0441 ordered_query3870
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 57 39 51
        156 3 2 16 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0459 ordered_query2664
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 39 57 6
        156 3 15 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3456 ordered_query3825
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0277 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 57 39 6
        5 2 21 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3474 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0600 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0432_1918 :
    rowColumnCheck integerGrams directData pair0432 1918 = true := by
  apply row_decoded_column integerGrams directData pair0432 pair1918
    1918 pair_query1918.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0432 pair1918
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0432 pair1918
      6 51 40 58 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0432.permutations pair_query1918.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0432 pair1918
        432 1918 153 2 2 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0432 pair_query1918
        holo_map153 holo_dim2 holo_nums2
        entry_holo2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 40 58 51
        13 3 3 16 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0442 ordered_query3937
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 58 40 51
        148 3 3 16 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0460 ordered_query2731
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0070 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 40 58 6
        148 3 15 10 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3457 ordered_query3892
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 51 58 40 6
        13 3 15 10 18
        1 1 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3475 ordered_query2686
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0280 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0433_0184 :
    rowColumnCheck integerGrams directData pair0433 184 = true := by
  apply row_decoded_column integerGrams directData pair0433 pair0184
    184 pair_query0184.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0433 pair0184
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0433 pair0184
      6 52 2 53 0
      0 0 0 0
      pair_query0433.permutations pair_query0184.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0433 pair0184
        433 184 217 3 6 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0433 pair_query0184
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 53 52
        4 1 12 38 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query3603
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0518 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 53 2 52
        221 3 5 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0455 ordered_query0186
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 2 53 6
        221 3 11 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3486 ordered_query3557
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 53 2 6
        4 1 28 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3537 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1122 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0433_0433 :
    rowColumnCheck integerGrams directData pair0433 433 = true := by
  apply row_decoded_column integerGrams directData pair0433 pair0433
    433 pair_query0433.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0433 pair0433
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0433 pair0433
      6 52 6 52 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0433.permutations pair_query0433.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0433 pair0433
        433 433 217 3 6 6 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0433 pair_query0433
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 52 52
        0 0 6 52 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query3536
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0454 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 52 6 52
        217 3 6 6 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0454 ordered_query0454
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 6 52 6
        217 3 12 12 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3490 ordered_query3490
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 52 6 6
        0 0 52 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3536 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3490 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0433_0666 :
    rowColumnCheck integerGrams directData pair0433 666 = true := by
  apply row_decoded_column integerGrams directData pair0433 pair0666
    666 pair_query0666.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0433 pair0666
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0433 pair0666
      6 52 10 51 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0433.permutations pair_query0666.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0433 pair0666
        433 666 217 3 6 5 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0433 pair_query0666
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 51 52
        64 1 32 38 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query3469
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1318 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 10 52
        153 2 2 3 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0453 ordered_query0722
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 10 51 6
        153 2 12 11 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3494 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 51 10 6
        64 1 28 22 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3535 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1142 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0433_0775 :
    rowColumnCheck integerGrams directData pair0433 775 = true := by
  apply row_decoded_column integerGrams directData pair0433 pair0775
    775 pair_query0775.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0433 pair0775
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0433 pair0775
      6 52 12 49 0
      0 0 0 0
      pair_query0433.permutations pair_query0775.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0433 pair0775
        433 775 217 3 6 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0433 pair_query0775
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 49 52
        204 2 21 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0414 ordered_query3335
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0594 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 12 52
        21 2 3 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0451 ordered_query0856
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 12 49 6
        21 2 18 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3496 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0516 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 49 12 6
        204 2 15 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3533 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0444 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0433_0830 :
    rowColumnCheck integerGrams directData pair0433 830 = true := by
  apply row_decoded_column integerGrams directData pair0433 pair0830
    830 pair_query0830.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0433 pair0830
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0433 pair0830
      6 52 13 50 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0433.permutations pair_query0830.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0433 pair0830
        433 830 217 3 6 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0433 pair_query0830
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 50 52
        196 2 22 6 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0415 ordered_query3402
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0622 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 50 13 52
        29 3 3 6 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0452 ordered_query0923
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 13 50 6
        29 3 12 10 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3497 ordered_query3356
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 50 13 6
        196 2 15 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3534 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0447 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0433_0880 :
    rowColumnCheck integerGrams directData pair0433 880 = true := by
  apply row_decoded_column integerGrams directData pair0433 pair0880
    880 pair_query0880.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0433 pair0880
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0433 pair0880
      6 52 14 47 0
      0 0 0 0
      pair_query0433.permutations pair_query0880.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0433 pair0880
        433 880 217 3 6 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0433 pair_query0880
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 47 52
        68 1 22 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query3201
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0888 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 47 14 52
        157 3 2 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0449 ordered_query0990
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 14 47 6
        157 3 12 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3498 ordered_query3155
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 47 14 6
        68 1 18 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3531 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0752 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0433_0933 :
    rowColumnCheck integerGrams directData pair0433 933 = true := by
  apply row_decoded_column integerGrams directData pair0433 pair0933
    933 pair_query0933.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0433 pair0933
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0433 pair0933
      6 52 15 48 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0433.permutations pair_query0933.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0433 pair0933
        433 933 217 3 6 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0433 pair_query0933
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 48 52
        76 2 22 6 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0417 ordered_query3268
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0622 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 48 15 52
        149 3 3 6 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0450 ordered_query1057
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 15 48 6
        149 3 12 10 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3499 ordered_query3222
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 48 15 6
        76 2 15 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3532 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0447 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0433_1896 :
    rowColumnCheck integerGrams directData pair0433 1896 = true := by
  apply row_decoded_column integerGrams directData pair0433 pair1896
    1896 pair_query1896.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0433 pair1896
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0433 pair1896
      6 52 39 63 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0433.permutations pair_query1896.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0433 pair1896
        433 1896 217 3 6 7 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0433 pair_query1896
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 63 52
        5 2 3 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0441 ordered_query4273
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 63 39 52
        220 3 5 16 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0465 ordered_query2665
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 39 63 6
        220 3 15 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3523 ordered_query4227
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0283 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 63 39 6
        5 2 22 12 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3547 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0628 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0433_1994 :
    rowColumnCheck integerGrams directData pair0433 1994 = true := by
  apply row_decoded_column integerGrams directData pair0433 pair1994
    1994 pair_query1994.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0433 pair1994
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0433 pair1994
      6 52 43 59 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query0433.permutations pair_query1994.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0433 pair1994
        433 1994 217 3 6 8 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0433 pair_query1994
        holo_map217 holo_dim3 holo_nums3
        entry_holo3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 43 59 52
        205 3 5 16 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0445 ordered_query4005
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0106 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 43 52
        20 2 3 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0461 ordered_query2933
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 43 59 6
        20 2 22 12 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3527 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0628 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 52 59 43 6
        205 3 15 13 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3543 ordered_query2887
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0283 (by decide +kernel))
  · exact scalar056_05

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0434_0183 :
    rowColumnCheck integerGrams directData pair0434 183 = true := by
  apply row_decoded_column integerGrams directData pair0434 pair0183
    183 pair_query0183.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0434 pair0183
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0434 pair0183
      6 53 2 52 0
      0 0 0 0
      pair_query0434.permutations pair_query0183.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0434 pair0183
        434 183 221 3 5 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0434 pair_query0183
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 52 53
        4 1 12 28 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query3537
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0508 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 52 2 53
        217 3 6 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0454 ordered_query0187
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 2 52 6
        217 3 11 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3553 ordered_query3490
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 52 2 6
        4 1 38 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3603 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1522 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0434_0434 :
    rowColumnCheck integerGrams directData pair0434 434 = true := by
  apply row_decoded_column integerGrams directData pair0434 pair0434
    434 pair_query0434.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0434 pair0434
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0434 pair0434
      6 53 6 53 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0434.permutations pair_query0434.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0434 pair0434
        434 434 221 3 5 5 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0434 pair_query0434
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 53 53
        0 0 6 53 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query3604
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0455 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 53 6 53
        221 3 5 5 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0455 ordered_query0455
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 6 53 6
        221 3 13 13 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3557 ordered_query3557
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 53 6 6
        0 0 53 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3604 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3557 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0434_0549 :
    rowColumnCheck integerGrams directData pair0434 549 = true := by
  apply row_decoded_column integerGrams directData pair0434 pair0549
    549 pair_query0549.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0434 pair0549
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0434 pair0549
      6 53 8 49 0
      0 0 0 0
      pair_query0434.permutations pair_query0549.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0434 pair0549
        434 549 221 3 5 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0434 pair_query0549
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 49 53
        200 2 25 6 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0410 ordered_query3336
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0706 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 8 53
        21 2 3 8 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0451 ordered_query0589
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 8 49 6
        21 2 19 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3559 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0544 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 49 8 6
        200 2 15 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query3600 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0440 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0434_0608 :
    rowColumnCheck integerGrams directData pair0434 608 = true := by
  apply row_decoded_column integerGrams directData pair0434 pair0608
    608 pair_query0608.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0434 pair0608
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0434 pair0608
      6 53 9 50 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0434.permutations pair_query0608.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0434 pair0608
        434 608 221 3 5 3 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0434 pair_query0608
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 50 53
        192 2 26 6 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0411 ordered_query3403
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0734 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 50 9 53
        29 3 3 5 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0452 ordered_query0656
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 9 50 6
        29 3 13 10 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3560 ordered_query3356
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 50 9 6
        192 2 15 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3601 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0443 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0434_0662 :
    rowColumnCheck integerGrams directData pair0434 662 = true := by
  apply row_decoded_column integerGrams directData pair0434 pair0662
    662 pair_query0662.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0434 pair0662
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0434 pair0662
      6 53 10 47 0
      0 0 0 0
      pair_query0434.permutations pair_query0662.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0434 pair0662
        434 662 221 3 5 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0434 pair_query0662
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 47 53
        64 1 32 8 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query3202
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1288 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 47 10 53
        157 3 2 5 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0449 ordered_query0723
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 10 47 6
        157 3 13 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3561 ordered_query3155
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0241 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 47 10 6
        64 1 18 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3598 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0742 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0434_0719 :
    rowColumnCheck integerGrams directData pair0434 719 = true := by
  apply row_decoded_column integerGrams directData pair0434 pair0719
    719 pair_query0719.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0434 pair0719
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0434 pair0719
      6 53 11 48 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0434.permutations pair_query0719.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0434 pair0719
        434 719 221 3 5 4 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0434 pair_query0719
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 48 53
        72 2 26 6 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0413 ordered_query3269
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0734 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 48 11 53
        149 3 3 5 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0450 ordered_query0790
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 11 48 6
        149 3 13 10 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3562 ordered_query3222
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0244 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 48 11 6
        72 2 15 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3599 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0443 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0434_0884 :
    rowColumnCheck integerGrams directData pair0434 884 = true := by
  apply row_decoded_column integerGrams directData pair0434 pair0884
    884 pair_query0884.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0434 pair0884
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0434 pair0884
      6 53 14 51 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0434.permutations pair_query0884.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0434 pair0884
        434 884 221 3 5 6 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0434 pair_query0884
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 51 53
        68 1 22 28 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query3470
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0908 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 14 53
        153 2 2 4 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0453 ordered_query0991
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 14 51 6
        153 2 13 11 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3565 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0375 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 51 14 6
        68 1 38 32 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3602 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1552 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0434_1895 :
    rowColumnCheck integerGrams directData pair0434 1895 = true := by
  apply row_decoded_column integerGrams directData pair0434 pair1895
    1895 pair_query1895.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0434 pair1895
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0434 pair1895
      6 53 39 62 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0434.permutations pair_query1895.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0434 pair1895
        434 1895 221 3 5 7 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0434 pair_query1895
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 62 53
        5 2 3 26 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0441 ordered_query4207
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 62 39 53
        216 3 6 16 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0464 ordered_query2666
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 39 62 6
        216 3 15 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3590 ordered_query4160
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 62 39 6
        5 2 23 12 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3613 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0656 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0434_1970 :
    rowColumnCheck integerGrams directData pair0434 1970 = true := by
  apply row_decoded_column integerGrams directData pair0434 pair1970
    1970 pair_query1970.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0434 pair1970
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0434 pair1970
      6 53 42 59 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0434.permutations pair_query1970.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0434 pair1970
        434 1970 221 3 5 8 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0434 pair_query1970
        holo_map221 holo_dim3 holo_nums3
        entry_holo3_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 42 59 53
        201 3 6 16 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0444 ordered_query4006
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0124 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 42 53
        20 2 3 26 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0461 ordered_query2867
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 42 59 6
        20 2 23 12 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3593 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0656 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 53 59 42 6
        201 3 15 12 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3610 ordered_query2820
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0282 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_0435_0435 :
    rowColumnCheck integerGrams directData pair0435 435 = true := by
  apply row_decoded_column integerGrams directData pair0435 pair0435
    435 pair_query0435.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0435 pair0435
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0435 pair0435
      6 54 6 54 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query0435.permutations pair_query0435.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0435 pair0435
        435 435 159 4 0 0 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query0435 pair_query0435
        holo_map159 holo_dim4 holo_nums4
        entry_holo4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 54 54
        0 0 6 54 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query3672
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0456 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 54 6 54
        159 4 0 0 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query0456 ordered_query0456
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 6 54 6
        159 4 5 5 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3624 ordered_query3624
        mixed_map159 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 54 6 6
        0 0 54 6 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query3672 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3624 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_0435_1086 :
    rowColumnCheck integerGrams directData pair0435 1086 = true := by
  apply row_decoded_column integerGrams directData pair0435 pair1086
    1086 pair_query1086.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0435 pair1086
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0435 pair1086
      6 54 18 51 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0435.permutations pair_query1086.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0435 pair1086
        435 1086 159 4 0 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0435 pair_query1086
        holo_map159 holo_dim4 holo_nums4
        entry_holo4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 51 54
        6 2 3 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0420 ordered_query3471
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 18 54
        153 2 2 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0453 ordered_query1260
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 18 51 6
        153 2 14 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3636 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0403 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 51 18 6
        6 2 15 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3669 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0432 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0435_1179 :
    rowColumnCheck integerGrams directData pair0435 1179 = true := by
  apply row_decoded_column integerGrams directData pair0435 pair1179
    1179 pair_query1179.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0435 pair1179
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0435 pair1179
      6 54 20 49 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0435.permutations pair_query1179.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0435 pair1179
        435 1179 159 4 0 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0435 pair_query1179
        holo_map159 holo_dim4 holo_nums4
        entry_holo4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 49 54
        138 2 2 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0422 ordered_query3337
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 20 54
        21 2 3 5 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0451 ordered_query1394
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0089 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 20 49 6
        21 2 14 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3638 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0404 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 54 49 20 6
        138 2 15 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3667 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0431 (by decide +kernel))
  · exact scalar036_00

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0436_0436 :
    rowColumnCheck integerGrams directData pair0436 436 = true := by
  apply row_decoded_column integerGrams directData pair0436 pair0436
    436 pair_query0436.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0436 pair0436
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0436 pair0436
      6 55 6 55 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query0436.permutations pair_query0436.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0436 pair0436
        436 436 191 4 0 0 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query0436 pair_query0436
        holo_map191 holo_dim4 holo_nums4
        entry_holo4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 55 55
        0 0 6 55 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query3740
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0457 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 55 6 55
        191 4 0 0 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query0457 ordered_query0457
        mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 6 55 6
        191 4 5 5 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3691 ordered_query3691
        mixed_map191 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 55 6 6
        0 0 55 6 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query3740 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3691 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_0436_1401 :
    rowColumnCheck integerGrams directData pair0436 1401 = true := by
  apply row_decoded_column integerGrams directData pair0436 pair1401
    1401 pair_query1401.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0436 pair1401
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0436 pair1401
      6 55 25 51 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0436.permutations pair_query1401.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0436 pair1401
        436 1401 191 4 0 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0436 pair_query1401
        holo_map191 holo_dim4 holo_nums4
        entry_holo4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 51 55
        38 2 3 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0427 ordered_query3472
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 25 55
        153 2 2 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0453 ordered_query1730
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 25 51 6
        153 2 15 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3710 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0431 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 51 25 6
        38 2 15 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3736 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0432 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0436_1480 :
    rowColumnCheck integerGrams directData pair0436 1480 = true := by
  apply row_decoded_column integerGrams directData pair0436 pair1480
    1480 pair_query1480.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0436 pair1480
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0436 pair1480
      6 55 27 49 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0436.permutations pair_query1480.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0436 pair1480
        436 1480 191 4 0 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0436 pair_query1480
        holo_map191 holo_dim4 holo_nums4
        entry_holo4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 49 55
        170 2 2 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0429 ordered_query3338
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 27 55
        21 2 3 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0451 ordered_query1864
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 27 49 6
        21 2 15 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3712 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0432 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 55 49 27 6
        170 2 15 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3734 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0431 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0437_0437 :
    rowColumnCheck integerGrams directData pair0437 437 = true := by
  apply row_decoded_column integerGrams directData pair0437 pair0437
    437 pair_query0437.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0437 pair0437
    23865452385123749400000000000 16 4
    (227743969439625515116029465312 + (13743890119765357551499506552 + (15576839471164381290485760792 + (15576839471164381290485760792 + 13743890119765357551499506552))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0437 pair0437
      6 56 6 56 227743969439625515116029465312
      13743890119765357551499506552 15576839471164381290485760792 15576839471164381290485760792 13743890119765357551499506552
      pair_query0437.permutations pair_query0437.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0437 pair0437
        437 437 189 4 0 0 3
        1 1 227743969439625515116029465312 227743969439625515116029465312
        _ _ IntegerQuarticData.holo4 pair_query0437 pair_query0437
        holo_map189 holo_dim4 holo_nums4
        entry_holo4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 56 56
        0 0 6 56 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query3808
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0458 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 56 6 56
        189 4 0 0 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query0458 ordered_query0458
        mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0000 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 6 56 6
        189 4 5 5 6
        1 1 15576839471164381290485760792 15576839471164381290485760792 IntegerQuarticData.mixed4
        ordered_query3758 ordered_query3758
        mixed_map189 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 56 6 6
        0 0 56 6 67
        1 1 13743890119765357551499506552 13743890119765357551499506552 IntegerQuarticData.mixed0
        ordered_query3808 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3758 (by decide +kernel))
  · exact scalar036_04

theorem coefficient_0437_1667 :
    rowColumnCheck integerGrams directData pair0437 1667 = true := by
  apply row_decoded_column integerGrams directData pair0437 pair1667
    1667 pair_query1667.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0437 pair1667
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0437 pair1667
      6 56 32 51 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0437.permutations pair_query1667.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0437 pair1667
        437 1667 189 4 0 1 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0437 pair_query1667
        holo_map189 holo_dim4 holo_nums4
        entry_holo4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 51 56
        36 2 3 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0434 ordered_query3473
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 32 56
        153 2 2 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0453 ordered_query2200
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0063 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 32 51 6
        153 2 16 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3784 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0459 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 51 32 6
        36 2 15 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3803 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0432 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0437_1732 :
    rowColumnCheck integerGrams directData pair0437 1732 = true := by
  apply row_decoded_column integerGrams directData pair0437 pair1732
    1732 pair_query1732.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0437 pair1732
    23865452385123749400000000000 0 4
    ((-111097954726646337024099216120) + (3909036296537834856024804030 + (3909036296537834856024804030 + (3909036296537834856024804030 + 3909036296537834856024804030))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0437 pair1732
      6 56 34 49 (-111097954726646337024099216120)
      3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030 3909036296537834856024804030
      pair_query0437.permutations pair_query1732.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0437 pair1732
        437 1732 189 4 0 2 3
        1 1 (-111097954726646337024099216120) (-111097954726646337024099216120)
        _ _ IntegerQuarticData.holo4 pair_query0437 pair_query1732
        holo_map189 holo_dim4 holo_nums4
        entry_holo4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 49 56
        168 2 2 6 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0436 ordered_query3339
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 34 56
        21 2 3 7 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query0451 ordered_query2334
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 34 49 6
        21 2 16 12 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3786 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0460 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 56 49 34 6
        168 2 15 11 28
        1 1 3909036296537834856024804030 3909036296537834856024804030 IntegerQuarticData.mixed2
        ordered_query3801 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0431 (by decide +kernel))
  · exact scalar036_00

theorem coefficient_0438_0192 :
    rowColumnCheck integerGrams directData pair0438 192 = true := by
  apply row_decoded_column integerGrams directData pair0438 pair0192
    192 pair_query0192.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0438 pair0192
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0438 pair0192
      6 57 2 61 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0438.permutations pair_query0192.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0438 pair0192
        438 192 156 3 2 0 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0438 pair_query0192
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0018 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 61 57
        4 1 12 19 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0404 ordered_query4144
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0499 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 61 2 57
        152 2 2 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0463 ordered_query0191
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 2 61 6
        152 2 10 11 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3821 ordered_query4093
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0291 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 61 2 6
        4 1 9 2 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3880 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0362 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0438_0317 :
    rowColumnCheck integerGrams directData pair0438 317 = true := by
  apply row_decoded_column integerGrams directData pair0438 pair0317
    317 pair_query0317.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0438 pair0317
    23865452385123749400000000000 0 4
    ((-96808015249798829579142509970) + ((-401370252770056874005651950) + (664548466124866358826300510 + (664548466124866358826300510 + 418479029824156135495560900))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0438 pair0317
      6 57 4 59 (-96808015249798829579142509970)
      (-401370252770056874005651950) 664548466124866358826300510 664548466124866358826300510 418479029824156135495560900
      pair_query0438.permutations pair_query0317.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0438 pair0317
        438 317 156 3 2 1 9
        1 1 (-96808015249798829579142509970) (-96808015249798829579142509970)
        _ _ IntegerQuarticData.holo3 pair_query0438 pair_query0317
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0019 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 59 57
        136 1 11 19 40
        1 1 (-401370252770056874005651950) (-401370252770056874005651950) IntegerQuarticData.mixed1
        ordered_query0406 ordered_query4010
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0459 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 4 57
        20 2 3 1 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query0461 ordered_query0325
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0085 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 4 59 6
        20 2 10 12 28
        1 1 664548466124866358826300510 664548466124866358826300510 IntegerQuarticData.mixed2
        ordered_query3823 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0292 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 59 4 6
        136 1 9 1 40
        1 1 418479029824156135495560900 418479029824156135495560900 IntegerQuarticData.mixed1
        ordered_query3878 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0361 (by decide +kernel))
  · exact scalar036_02

theorem coefficient_0438_0380 :
    rowColumnCheck integerGrams directData pair0438 380 = true := by
  apply row_decoded_column integerGrams directData pair0438 pair0380
    380 pair_query0380.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0438 pair0380
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0438 pair0380
      6 57 5 60 0
      0 0 0 0
      pair_query0438.permutations pair_query0380.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0438 pair0380
        438 380 156 3 2 3 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0438 pair_query0380
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0021 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 60 57
        128 1 21 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query4077
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0859 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 60 5 57
        28 3 3 2 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0462 ordered_query0392
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 5 60 6
        28 3 7 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3824 ordered_query4026
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 60 5 6
        128 1 9 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3879 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0391 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0438_0438 :
    rowColumnCheck integerGrams directData pair0438 438 = true := by
  apply row_decoded_column integerGrams directData pair0438 pair0438
    438 pair_query0438.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0438 pair0438
    23865452385123749400000000000 16 4
    (199164090613591000243996319670 + ((-21068275731179249514391009560) + (64675141289472036797976301800 + (64682748180780454786809397650 + (-21068275731179249514391009560)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0438 pair0438
      6 57 6 57 199164090613591000243996319670
      (-21068275731179249514391009560) 64675141289472036797976301800 64682748180780454786809397650 (-21068275731179249514391009560)
      pair_query0438.permutations pair_query0438.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0438 pair0438
        438 438 156 3 2 2 9
        1 1 199164090613591000243996319670 199164090613591000243996319670
        _ _ IntegerQuarticData.holo3 pair_query0438 pair_query0438
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0020 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 57 57
        0 0 6 57 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query0408 ordered_query3876
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0459 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 57 6 57
        156 3 2 2 18
        1 1 64675141289472036797976301800 64675141289472036797976301800 IntegerQuarticData.mixed3
        ordered_query0459 ordered_query0459
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 6 57 6
        156 3 7 7 18
        1 1 64682748180780454786809397650 64682748180780454786809397650 IntegerQuarticData.mixed3
        ordered_query3825 ordered_query3825
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0133 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 57 6 6
        0 0 57 6 67
        1 1 (-21068275731179249514391009560) (-21068275731179249514391009560) IntegerQuarticData.mixed0
        ordered_query3876 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3825 (by decide +kernel))
  · exact scalar036_03

theorem coefficient_0438_0499 :
    rowColumnCheck integerGrams directData pair0438 499 = true := by
  apply row_decoded_column integerGrams directData pair0438 pair0499
    499 pair_query0499.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0438 pair0499
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0438 pair0499
      6 57 7 58 0
      0 0 0 0
      pair_query0438.permutations pair_query0499.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0438 pair0499
        438 499 156 3 2 4 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0438 pair_query0499
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0022 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 58 57
        8 1 21 19 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query3943
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0859 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 58 7 57
        148 3 3 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0460 ordered_query0526
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 7 58 6
        148 3 7 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3826 ordered_query3892
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0136 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 58 7 6
        8 1 9 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3877 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0391 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0438_0678 :
    rowColumnCheck integerGrams directData pair0438 678 = true := by
  apply row_decoded_column integerGrams directData pair0438 pair0678
    678 pair_query0678.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0438 pair0678
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0438 pair0678
      6 57 10 63 0
      0 0 0 0
      pair_query0438.permutations pair_query0678.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0438 pair0678
        438 678 156 3 2 5 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0438 pair_query0678
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 63 57
        64 1 32 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query4278
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1299 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 63 10 57
        220 3 5 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0465 ordered_query0727
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0092 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 10 63 6
        220 3 7 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3829 ordered_query4227
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0139 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 63 10 6
        64 1 9 22 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3882 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0382 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0438_0895 :
    rowColumnCheck integerGrams directData pair0438 895 = true := by
  apply row_decoded_column integerGrams directData pair0438 pair0895
    895 pair_query0895.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0438 pair0895
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0438 pair0895
      6 57 14 62 0
      0 0 0 0
      pair_query0438.permutations pair_query0895.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0438 pair0895
        438 895 156 3 2 6 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0438 pair_query0895
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0024 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 62 57
        68 1 22 19 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query4211
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0899 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 62 14 57
        216 3 6 2 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0464 ordered_query0995
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0110 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 14 62 6
        216 3 7 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3833 ordered_query4160
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0138 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 62 14 6
        68 1 9 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query3881 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0392 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0438_1884 :
    rowColumnCheck integerGrams directData pair0438 1884 = true := by
  apply row_decoded_column integerGrams directData pair0438 pair1884
    1884 pair_query1884.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0438 pair1884
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0438 pair1884
      6 57 39 51 0
      0 0 0 0
      pair_query0438.permutations pair_query1884.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0438 pair1884
        438 1884 156 3 2 8 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0438 pair_query1884
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0026 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 51 57
        5 2 3 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0441 ordered_query3474
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 39 57
        153 2 2 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0453 ordered_query2670
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 39 51 6
        153 2 24 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3858 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0683 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 51 39 6
        5 2 24 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3870 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0684 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0438_1935 :
    rowColumnCheck integerGrams directData pair0438 1935 = true := by
  apply row_decoded_column integerGrams directData pair0438 pair1935
    1935 pair_query1935.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0438 pair1935
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0438 pair1935
      6 57 41 49 0
      0 0 0 0
      pair_query0438.permutations pair_query1935.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0438 pair1935
        438 1935 156 3 2 7 9
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo3 pair_query0438 pair_query1935
        holo_map156 holo_dim3 holo_nums3
        entry_holo3_0025 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 49 57
        137 2 2 21 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0443 ordered_query3340
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0077 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 41 57
        21 2 3 21 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0451 ordered_query2804
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 41 49 6
        21 2 24 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3860 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0684 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 57 49 41 6
        137 2 24 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3868 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0683 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0439_0256 :
    rowColumnCheck integerGrams directData pair0439 256 = true := by
  apply row_decoded_column integerGrams directData pair0439 pair0256
    256 pair_query0256.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0439 pair0256
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0439 pair0256
      6 58 3 61 0
      0 0 0 0
      pair_query0439.permutations pair_query0256.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0439 pair0256
        439 256 148 3 3 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0439 pair_query0256
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 61 58
        12 2 18 16 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0405 ordered_query4145
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0520 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 61 3 58
        152 2 2 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0463 ordered_query0259
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0065 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 3 61 6
        152 2 18 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3889 ordered_query4093
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0515 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 61 3 6
        12 2 7 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query3947 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0205 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0439_0318 :
    rowColumnCheck integerGrams directData pair0439 318 = true := by
  apply row_decoded_column integerGrams directData pair0439 pair0318
    318 pair_query0318.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0439 pair0318
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0439 pair0318
      6 58 4 60 0
      0 0 0 0
      pair_query0439.permutations pair_query0318.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0439 pair0318
        439 318 148 3 3 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0439 pair_query0318
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 60 58
        136 1 11 39 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query4078
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0479 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 60 4 58
        28 3 3 1 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0462 ordered_query0326
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 4 60 6
        28 3 8 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query3890 ordered_query4026
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 60 4 6
        136 1 29 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query3946 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1161 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0439_0379 :
    rowColumnCheck integerGrams directData pair0439 379 = true := by
  apply row_decoded_column integerGrams directData pair0439 pair0379
    379 pair_query0379.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0439 pair0379
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0439 pair0379
      6 58 5 59 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0439.permutations pair_query0379.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0439 pair0379
        439 379 148 3 3 4 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0439 pair_query0379
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 59 58
        128 1 21 29 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query4011
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0869 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 5 58
        20 2 3 2 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0461 ordered_query0393
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0086 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 5 59 6
        20 2 11 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query3891 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0320 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 59 5 6
        128 1 39 31 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query3945 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1591 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0439_0439 :
    rowColumnCheck integerGrams directData pair0439 439 = true := by
  apply row_decoded_column integerGrams directData pair0439 pair0439
    439 pair_query0439.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0439 pair0439
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0439 pair0439
      6 58 6 58 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0439.permutations pair_query0439.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0439 pair0439
        439 439 148 3 3 3 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0439 pair_query0439
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 58 58
        0 0 6 58 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query3944
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0460 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 58 6 58
        148 3 3 3 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0460 ordered_query0460
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 6 58 6
        148 3 10 10 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query3892 ordered_query3892
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 58 6 6
        0 0 58 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query3944 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3892 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0439_0498 :
    rowColumnCheck integerGrams directData pair0439 498 = true := by
  apply row_decoded_column integerGrams directData pair0439 pair0498
    498 pair_query0498.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0439 pair0498
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0439 pair0498
      6 58 7 57 0
      0 0 0 0
      pair_query0439.permutations pair_query0498.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0439 pair0498
        439 498 148 3 3 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0439 pair_query0498
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 57 58
        8 1 21 9 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query3877
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0849 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 57 7 58
        156 3 2 4 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0459 ordered_query0527
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 7 57 6
        156 3 9 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3893 ordered_query3825
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0169 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 57 7 6
        8 1 19 31 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query3943 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0791 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0439_0734 :
    rowColumnCheck integerGrams directData pair0439 734 = true := by
  apply row_decoded_column integerGrams directData pair0439 pair0734
    734 pair_query0734.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0439 pair0734
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0439 pair0734
      6 58 11 63 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0439.permutations pair_query0734.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0439 pair0734
        439 734 148 3 3 5 9
        (-1) 1 (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0439 pair_query0734
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 11 63 58
        72 2 26 16 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0413 ordered_query4279
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0744 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 63 11 58
        220 3 5 4 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0465 ordered_query0795
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0094 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 11 63 6
        220 3 9 13 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3897 ordered_query4227
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0175 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 63 11 6
        72 2 7 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3949 ordered_query0743
        mixed_map072 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0219 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0439_0947 :
    rowColumnCheck integerGrams directData pair0439 947 = true := by
  apply row_decoded_column integerGrams directData pair0439 pair0947
    947 pair_query0947.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0439 pair0947
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0439 pair0947
      6 58 15 62 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0439.permutations pair_query0947.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0439 pair0947
        439 947 148 3 3 6 9
        (-1) 1 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0439 pair_query0947
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 62 58
        76 2 22 16 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0417 ordered_query4212
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0632 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 62 15 58
        216 3 6 4 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0464 ordered_query1063
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0112 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 15 62 6
        216 3 9 12 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3901 ordered_query4160
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0174 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 62 15 6
        76 2 7 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3948 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0223 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0439_1911 :
    rowColumnCheck integerGrams directData pair0439 1911 = true := by
  apply row_decoded_column integerGrams directData pair0439 pair1911
    1911 pair_query1911.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0439 pair1911
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (23290947369021169875057275970 + (2556943669287072203584182165 + (2556943669287072203584182165 + 23290947369021169875057275970))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0439 pair1911
      6 58 40 51 (-147157591617111481757282916270)
      23290947369021169875057275970 2556943669287072203584182165 2556943669287072203584182165 23290947369021169875057275970
      pair_query0439.permutations pair_query1911.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0439 pair1911
        439 1911 148 3 3 8 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0439 pair_query1911
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 40 51 58
        13 3 3 15 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0442 ordered_query3475
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 40 58
        153 2 2 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0453 ordered_query2738
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 40 51 6
        153 2 26 11 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query3926 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0739 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 51 40 6
        13 3 16 10 18
        1 1 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query3937 ordered_query2686
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
  · exact scalar056_05

theorem coefficient_0439_1936 :
    rowColumnCheck integerGrams directData pair0439 1936 = true := by
  apply row_decoded_column integerGrams directData pair0439 pair1936
    1936 pair_query1936.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0439 pair1936
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0439 pair1936
      6 58 41 50 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0439.permutations pair_query1936.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0439 pair1936
        439 1936 148 3 3 7 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0439 pair_query1936
        holo_map148 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 50 58
        137 2 2 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0443 ordered_query3408
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0079 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 50 41 58
        29 3 3 15 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0452 ordered_query2805
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 41 50 6
        29 3 16 10 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query3927 ordered_query3356
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 58 50 41 6
        137 2 26 11 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query3936 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0739 (by decide +kernel))
  · exact scalar056_02

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0440_0061 :
    rowColumnCheck integerGrams directData pair0440 61 = true := by
  apply row_decoded_column integerGrams directData pair0440 pair0061
    61 pair_query0061.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair0061
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0440 pair0061
      6 59 0 61 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0440.permutations pair_query0061.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0440 pair0061
        440 61 20 2 3 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0440 pair_query0061
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 61 59
        140 2 17 16 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0402 ordered_query4146
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0492 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 61 0 59
        152 2 2 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0463 ordered_query0059
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 0 61 6
        152 2 17 11 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query3953 ordered_query4093
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0487 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 61 0 6
        140 2 7 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query4014 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0196 (by decide +kernel))
  · exact scalar063_04

theorem coefficient_0440_0315 :
    rowColumnCheck integerGrams directData pair0440 315 = true := by
  apply row_decoded_column integerGrams directData pair0440 pair0315
    315 pair_query0315.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair0315
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0440 pair0315
      6 59 4 57 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0440.permutations pair_query0315.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0440 pair0315
        440 315 20 2 3 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0440 pair_query0315
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0043 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 57 59
        136 1 11 9 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query3878
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0449 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 57 4 59
        156 3 2 1 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0459 ordered_query0327
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 4 57 6
        156 3 8 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query3957 ordered_query3825
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0151 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 57 4 6
        136 1 19 1 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query4010 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0761 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0440_0378 :
    rowColumnCheck integerGrams directData pair0440 378 = true := by
  apply row_decoded_column integerGrams directData pair0440 pair0378
    378 pair_query0378.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair0378
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0440 pair0378
      6 59 5 58 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0440.permutations pair_query0378.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0440 pair0378
        440 378 20 2 3 2 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0440 pair_query0378
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0044 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 58 59
        128 1 21 39 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0407 ordered_query3945
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0879 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 58 5 59
        148 3 3 4 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0460 ordered_query0394
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 5 58 6
        148 3 9 10 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3958 ordered_query3892
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 58 5 6
        128 1 29 31 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4011 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1191 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0440_0440 :
    rowColumnCheck integerGrams directData pair0440 440 = true := by
  apply row_decoded_column integerGrams directData pair0440 pair0440
    440 pair_query0440.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair0440
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0440 pair0440
      6 59 6 59 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0440.permutations pair_query0440.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0440 pair0440
        440 440 20 2 3 3 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0440 pair_query0440
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 59 59
        0 0 6 59 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query4012
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0461 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 6 59
        20 2 3 3 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query0461 ordered_query0461
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0087 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 6 59 6
        20 2 12 12 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query3959 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0348 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 59 6 6
        0 0 59 6 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query4012 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_3959 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0440_0501 :
    rowColumnCheck integerGrams directData pair0440 501 = true := by
  apply row_decoded_column integerGrams directData pair0440 pair0501
    501 pair_query0501.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair0501
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0440 pair0501
      6 59 7 60 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0440.permutations pair_query0501.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0440 pair0501
        440 501 20 2 3 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0440 pair_query0501
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0046 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 60 59
        8 1 21 39 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0409 ordered_query4079
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0879 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 60 7 59
        28 3 3 4 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0462 ordered_query0528
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 7 60 6
        28 3 9 10 18
        1 1 (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query3960 ordered_query4026
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0172 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 60 7 6
        8 1 29 31 40
        1 1 (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4013 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1191 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0440_0563 :
    rowColumnCheck integerGrams directData pair0440 563 = true := by
  apply row_decoded_column integerGrams directData pair0440 pair0563
    563 pair_query0563.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair0563
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0440 pair0563
      6 59 8 63 0
      0 0 0 0
      pair_query0440.permutations pair_query0563.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0440 pair0563
        440 563 20 2 3 8 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0440 pair_query0563
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 8 63 59
        200 2 25 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0410 ordered_query4280
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0716 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 63 8 59
        220 3 5 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0465 ordered_query0595
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0091 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 8 63 6
        220 3 8 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3961 ordered_query4227
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0157 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 63 8 6
        200 2 7 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4016 ordered_query0542
        mixed_map200 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0216 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0440_0788 :
    rowColumnCheck integerGrams directData pair0440 788 = true := by
  apply row_decoded_column integerGrams directData pair0440 pair0788
    788 pair_query0788.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair0788
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0440 pair0788
      6 59 12 62 0
      0 0 0 0
      pair_query0440.permutations pair_query0788.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0440 pair0788
        440 788 20 2 3 9 14
        1 1 0 0
        _ _ IntegerQuarticData.holo2 pair_query0440 pair_query0788
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 62 59
        204 2 21 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0414 ordered_query4213
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0604 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 62 12 59
        216 3 6 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0464 ordered_query0863
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0109 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 12 62 6
        216 3 8 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query3965 ordered_query4160
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0156 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 62 12 6
        204 2 7 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4015 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0220 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0440_1194 :
    rowColumnCheck integerGrams directData pair0440 1194 = true := by
  apply row_decoded_column integerGrams directData pair0440 pair1194
    1194 pair_query1194.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair1194
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0440 pair1194
      6 59 20 64 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0440.permutations pair_query1194.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0440 pair1194
        440 1194 20 2 3 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0440 pair_query1194
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0047 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 20 64 59
        138 2 2 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0422 ordered_query4347
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 64 20 59
        158 4 0 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0466 ordered_query1399
        mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 20 64 6
        158 4 3 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3973 ordered_query4294
        mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 64 20 6
        138 2 7 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4017 ordered_query1346
        mixed_map138 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0207 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0440_1496 :
    rowColumnCheck integerGrams directData pair0440 1496 = true := by
  apply row_decoded_column integerGrams directData pair0440 pair1496
    1496 pair_query1496.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair1496
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0440 pair1496
      6 59 27 65 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0440.permutations pair_query1496.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0440 pair1496
        440 1496 20 2 3 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0440 pair_query1496
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0048 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 27 65 59
        170 2 2 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0429 ordered_query4414
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 65 27 59
        190 4 0 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0467 ordered_query1868
        mixed_map190 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 27 65 6
        190 4 3 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3980 ordered_query4361
        mixed_map190 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 65 27 6
        170 2 7 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4018 ordered_query1815
        mixed_map170 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0207 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0440_1749 :
    rowColumnCheck integerGrams directData pair0440 1749 = true := by
  apply row_decoded_column integerGrams directData pair0440 pair1749
    1749 pair_query1749.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair1749
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0440 pair1749
      6 59 34 66 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0440.permutations pair_query1749.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0440 pair1749
        440 1749 20 2 3 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0440 pair_query1749
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0049 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 34 66 59
        168 2 2 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0436 ordered_query4481
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0072 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 66 34 59
        188 4 0 2 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0468 ordered_query2337
        First066Data.first066_mixed_map188 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0002 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 34 66 6
        188 4 3 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query3987 ordered_query4428
        First066Data.first066_mixed_map188 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0023 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 66 34 6
        168 2 7 11 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4019 ordered_query2284
        First066Data.first066_mixed_map168 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0207 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0440_1827 :
    rowColumnCheck integerGrams directData pair0440 1827 = true := by
  apply row_decoded_column integerGrams directData pair0440 pair1827
    1827 pair_query1827.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair1827
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0440 pair1827
      6 59 37 51 0
      0 0 0 0
      pair_query0440.permutations pair_query1827.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0440 pair1827
        440 1827 20 2 3 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0440 pair_query1827
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0053 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 37 51 59
        141 3 2 15 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0439 ordered_query3476
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 37 59
        153 2 2 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0453 ordered_query2538
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 37 51 6
        153 2 25 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query3990 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0711 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 51 37 6
        141 3 16 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4004 ordered_query2485
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0295 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0440_1933 :
    rowColumnCheck integerGrams directData pair0440 1933 = true := by
  apply row_decoded_column integerGrams directData pair0440 pair1933
    1933 pair_query1933.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair1933
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0440 pair1933
      6 59 41 47 0
      0 0 0 0
      pair_query0440.permutations pair_query1933.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0440 pair1933
        440 1933 20 2 3 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0440 pair_query1933
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0052 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 47 59
        137 2 2 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0443 ordered_query3208
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0076 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 47 41 59
        157 3 2 15 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0449 ordered_query2806
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0051 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 41 47 6
        157 3 16 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query3994 ordered_query3155
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0295 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 47 41 6
        137 2 25 11 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4000 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0711 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0440_1964 :
    rowColumnCheck integerGrams directData pair0440 1964 = true := by
  apply row_decoded_column integerGrams directData pair0440 pair1964
    1964 pair_query1964.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair1964
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0440 pair1964
      6 59 42 53 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0440.permutations pair_query1964.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0440 pair1964
        440 1964 20 2 3 13 14
        1 (-1) 48051782847867806071640896320 (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0440 pair_query1964
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 42 53 59
        201 3 6 15 18
        (-1) 1 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0444 ordered_query3610
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 53 42 59
        221 3 5 15 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0455 ordered_query2873
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 42 53 6
        221 3 16 13 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query3995 ordered_query3557
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0301 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 53 42 6
        201 3 16 12 18
        1 (-1) 11852506673156797882089775920 (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4006 ordered_query2820
        mixed_map201 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0300 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0440_1987 :
    rowColumnCheck integerGrams directData pair0440 1987 = true := by
  apply row_decoded_column integerGrams directData pair0440 pair1987
    1987 pair_query1987.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0440 pair1987
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0440 pair1987
      6 59 43 52 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0440.permutations pair_query1987.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0440 pair1987
        440 1987 20 2 3 12 14
        1 (-1) (-48051782847867806071640896320) 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0440 pair_query1987
        holo_map020 holo_dim2 holo_nums2
        entry_holo2_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 43 52 59
        205 3 5 15 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0445 ordered_query3543
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0105 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 52 43 59
        217 3 6 15 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0454 ordered_query2940
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0123 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 43 52 6
        217 3 16 12 18
        (-1) (-1) 11852506673156797882089775920 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query3996 ordered_query3490
        mixed_map217 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0300 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 59 52 43 6
        205 3 16 13 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4005 ordered_query2887
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0301 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0441_0127 :
    rowColumnCheck integerGrams directData pair0441 127 = true := by
  apply row_decoded_column integerGrams directData pair0441 pair0127
    127 pair_query0127.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0441 pair0127
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0441 pair0127
      6 60 1 61 0
      0 0 0 0
      pair_query0441.permutations pair_query0127.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0441 pair0127
        441 127 28 3 3 0 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0441 pair_query0127
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0027 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 61 60
        132 2 18 16 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0403 ordered_query4147
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0520 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 61 1 60
        152 2 2 8 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0463 ordered_query0127
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0064 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 1 61 6
        152 2 19 11 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4021 ordered_query4093
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0543 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 61 1 6
        132 2 7 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4081 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0205 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0441_0316 :
    rowColumnCheck integerGrams directData pair0441 316 = true := by
  apply row_decoded_column integerGrams directData pair0441 pair0316
    316 pair_query0316.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0441 pair0316
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0441 pair0316
      6 60 4 58 0
      0 0 0 0
      pair_query0441.permutations pair_query0316.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0441 pair0316
        441 316 28 3 3 1 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0441 pair_query0316
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 4 58 60
        136 1 11 29 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query0406 ordered_query3946
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0469 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 58 4 60
        148 3 3 1 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0460 ordered_query0328
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 4 58 6
        148 3 8 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4024 ordered_query3892
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0154 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 58 4 6
        136 1 39 1 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query4078 ordered_query0274
        mixed_map136 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1561 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0441_0377 :
    rowColumnCheck integerGrams directData pair0441 377 = true := by
  apply row_decoded_column integerGrams directData pair0441 pair0377
    377 pair_query0377.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0441 pair0377
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0441 pair0377
      6 60 5 57 0
      0 0 0 0
      pair_query0441.permutations pair_query0377.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0441 pair0377
        441 377 28 3 3 2 9
        1 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0441 pair_query0377
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 5 57 60
        128 1 21 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0407 ordered_query3879
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0849 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 57 5 60
        156 3 2 3 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0459 ordered_query0395
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 5 57 6
        156 3 10 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4025 ordered_query3825
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0187 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 57 5 6
        128 1 19 31 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4077 ordered_query0341
        mixed_map128 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0791 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0441_0441 :
    rowColumnCheck integerGrams directData pair0441 441 = true := by
  apply row_decoded_column integerGrams directData pair0441 pair0441
    441 pair_query0441.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0441 pair0441
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0441 pair0441
      6 60 6 60 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0441.permutations pair_query0441.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0441 pair0441
        441 441 28 3 3 3 9
        1 1 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0441 pair_query0441
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 60 60
        0 0 6 60 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query4080
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0462 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 60 6 60
        28 3 3 3 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0462 ordered_query0462
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 6 60 6
        28 3 10 10 18
        1 1 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4026 ordered_query4026
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0190 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 60 6 6
        0 0 60 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4080 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4026 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0441_0500 :
    rowColumnCheck integerGrams directData pair0441 500 = true := by
  apply row_decoded_column integerGrams directData pair0441 pair0500
    500 pair_query0500.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0441 pair0500
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0441 pair0500
      6 60 7 59 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0441.permutations pair_query0500.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0441 pair0500
        441 500 28 3 3 4 9
        1 1 (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0441 pair_query0500
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 7 59 60
        8 1 21 29 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0409 ordered_query4013
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0869 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 7 60
        20 2 3 4 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0461 ordered_query0529
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0088 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 7 59 6
        20 2 13 12 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4027 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0376 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 59 7 6
        8 1 39 31 40
        1 1 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4079 ordered_query0475
        mixed_map008 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1591 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0441_0621 :
    rowColumnCheck integerGrams directData pair0441 621 = true := by
  apply row_decoded_column integerGrams directData pair0441 pair0621
    621 pair_query0621.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0441 pair0621
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0441 pair0621
      6 60 9 63 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0441.permutations pair_query0621.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0441 pair0621
        441 621 28 3 3 5 9
        1 1 (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0441 pair_query0621
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 9 63 60
        192 2 26 16 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0411 ordered_query4281
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0744 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 63 9 60
        220 3 5 3 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0465 ordered_query0663
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 9 63 6
        220 3 10 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4029 ordered_query4227
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0193 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 63 9 6
        192 2 7 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4083 ordered_query0609
        mixed_map192 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0219 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0441_0842 :
    rowColumnCheck integerGrams directData pair0441 842 = true := by
  apply row_decoded_column integerGrams directData pair0441 pair0842
    842 pair_query0842.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0441 pair0842
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0441 pair0842
      6 60 13 62 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0441.permutations pair_query0842.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0441 pair0842
        441 842 28 3 3 6 9
        1 1 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0441 pair_query0842
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 62 60
        196 2 22 16 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0415 ordered_query4214
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0632 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 62 13 60
        216 3 6 3 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0464 ordered_query0931
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0111 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 13 62 6
        216 3 10 12 18
        (-1) (-1) (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4033 ordered_query4160
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0192 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 62 13 6
        196 2 7 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4082 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0223 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0441_1856 :
    rowColumnCheck integerGrams directData pair0441 1856 = true := by
  apply row_decoded_column integerGrams directData pair0441 pair1856
    1856 pair_query1856.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0441 pair1856
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0441 pair1856
      6 60 38 51 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0441.permutations pair_query1856.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0441 pair1856
        441 1856 28 3 3 8 9
        1 (-1) (-147157591617111481757282916270) 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0441 pair_query1856
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 38 51 60
        133 3 3 15 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0440 ordered_query3477
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 51 38 60
        153 2 2 22 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0453 ordered_query2606
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 38 51 6
        153 2 27 11 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4058 ordered_query3423
        mixed_map153 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0767 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 51 38 6
        133 3 16 10 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4071 ordered_query2552
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_0441_1934 :
    rowColumnCheck integerGrams directData pair0441 1934 = true := by
  apply row_decoded_column integerGrams directData pair0441 pair1934
    1934 pair_query1934.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0441 pair1934
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0441 pair1934
      6 60 41 48 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0441.permutations pair_query1934.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0441 pair1934
        441 1934 28 3 3 7 9
        1 (-1) 147157591617111481757282916270 (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0441 pair_query1934
        holo_map028 holo_dim3 holo_nums3
        entry_holo3_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 41 48 60
        137 2 2 22 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0443 ordered_query3276
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0078 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 48 41 60
        149 3 3 15 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0450 ordered_query2807
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0069 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 41 48 6
        149 3 16 10 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4061 ordered_query3222
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0298 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 60 48 41 6
        137 2 27 11 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4068 ordered_query2753
        mixed_map137 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0767 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0442_0059 :
    rowColumnCheck integerGrams directData pair0442 59 = true := by
  apply row_decoded_column integerGrams directData pair0442 pair0059
    59 pair_query0059.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair0059
    23865452385123749400000000000 0 4
    ((-83152614785133090318484517154) + ((-3077298693035345688689974194) + ((-3077298684645607952067767229) + ((-3077298693035345688689974194) + (-3077298684645607952067767229)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0442 pair0059
      6 61 0 59 (-83152614785133090318484517154)
      (-3077298693035345688689974194) (-3077298684645607952067767229) (-3077298693035345688689974194) (-3077298684645607952067767229)
      pair_query0442.permutations pair_query0059.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0442 pair0059
        442 59 152 2 2 0 14
        1 1 (-83152614785133090318484517154) (-83152614785133090318484517154)
        _ _ IntegerQuarticData.holo2 pair_query0442 pair_query0059
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0028 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 0 59 61
        140 2 17 7 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query0402 ordered_query4014
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0483 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 0 61
        20 2 3 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query0461 ordered_query0061
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0084 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 0 59 6
        20 2 17 12 28
        1 1 (-3077298693035345688689974194) (-3077298693035345688689974194) IntegerQuarticData.mixed2
        ordered_query4087 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0488 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 59 0 6
        140 2 16 0 28
        1 1 (-3077298684645607952067767229) (-3077298684645607952067767229) IntegerQuarticData.mixed2
        ordered_query4146 ordered_query0006
        mixed_map140 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0448 (by decide +kernel))
  · exact scalar063_04

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0442_0126 :
    rowColumnCheck integerGrams directData pair0442 126 = true := by
  apply row_decoded_column integerGrams directData pair0442 pair0126
    126 pair_query0126.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair0126
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0442 pair0126
      6 61 1 60 0
      0 0 0 0
      pair_query0442.permutations pair_query0126.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0442 pair0126
        442 126 152 2 2 8 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0442 pair_query0126
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 1 60 61
        132 2 18 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0403 ordered_query4081
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0511 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 60 1 61
        28 3 3 0 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0462 ordered_query0128
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 1 60 6
        28 3 11 10 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4088 ordered_query4026
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 60 1 6
        132 2 16 9 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4147 ordered_query0073
        mixed_map132 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0457 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0442_0188 :
    rowColumnCheck integerGrams directData pair0442 188 = true := by
  apply row_decoded_column integerGrams directData pair0442 pair0188
    188 pair_query0188.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair0188
    23865452385123749400000000000 0 4
    ((-63257466758606961863604726690) + (14965203629633542800911740890 + ((-31067375020577560669109377545) + ((-31067375020577560669109377545) + 14965203629633542800911740890))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0442 pair0188
      6 61 2 57 (-63257466758606961863604726690)
      14965203629633542800911740890 (-31067375020577560669109377545) (-31067375020577560669109377545) 14965203629633542800911740890
      pair_query0442.permutations pair_query0188.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0442 pair0188
        442 188 152 2 2 1 14
        1 1 (-63257466758606961863604726690) (-63257466758606961863604726690)
        _ _ IntegerQuarticData.holo2 pair_query0442 pair_query0188
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 57 61
        4 1 12 9 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query3880
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0489 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 57 2 61
        156 3 2 0 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query0459 ordered_query0195
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0036 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 2 57 6
        156 3 11 7 18
        1 1 (-31067375020577560669109377545) (-31067375020577560669109377545) IntegerQuarticData.mixed3
        ordered_query4089 ordered_query3825
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0205 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 57 2 6
        4 1 19 2 40
        1 1 14965203629633542800911740890 14965203629633542800911740890 IntegerQuarticData.mixed1
        ordered_query4144 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0762 (by decide +kernel))
  · exact scalar063_03

theorem coefficient_0442_0253 :
    rowColumnCheck integerGrams directData pair0442 253 = true := by
  apply row_decoded_column integerGrams directData pair0442 pair0253
    253 pair_query0253.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair0253
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0442 pair0253
      6 61 3 58 0
      0 0 0 0
      pair_query0442.permutations pair_query0253.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0442 pair0253
        442 253 152 2 2 9 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0442 pair_query0253
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0037 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 3 58 61
        12 2 18 7 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0405 ordered_query3947
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0511 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 58 3 61
        148 3 3 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0460 ordered_query0262
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 3 58 6
        148 3 11 10 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4090 ordered_query3892
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0208 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 58 3 6
        12 2 16 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4145 ordered_query0207
        mixed_map012 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0457 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0442_0442 :
    rowColumnCheck integerGrams directData pair0442 442 = true := by
  apply row_decoded_column integerGrams directData pair0442 pair0442
    442 pair_query0442.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair0442
    23865452385123749400000000000 16 4
    (243486655917582350599125459660 + (4188847519137673949287250520 + (17260538832813647151150019650 + (17260538832813647151150019650 + 4188847519137673949287250520))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0442 pair0442
      6 61 6 61 243486655917582350599125459660
      4188847519137673949287250520 17260538832813647151150019650 17260538832813647151150019650 4188847519137673949287250520
      pair_query0442.permutations pair_query0442.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0442 pair0442
        442 442 152 2 2 2 14
        1 1 243486655917582350599125459660 243486655917582350599125459660
        _ _ IntegerQuarticData.holo2 pair_query0442 pair_query0442
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0030 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 61 61
        0 0 6 61 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query4148
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0463 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 61 6 61
        152 2 2 2 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query0463 ordered_query0463
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 6 61 6
        152 2 11 11 28
        1 1 17260538832813647151150019650 17260538832813647151150019650 IntegerQuarticData.mixed2
        ordered_query4093 ordered_query4093
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 61 6 6
        0 0 61 6 67
        1 1 4188847519137673949287250520 4188847519137673949287250520 IntegerQuarticData.mixed0
        ordered_query4148 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4093 (by decide +kernel))
  · exact scalar063_06

theorem coefficient_0442_0677 :
    rowColumnCheck integerGrams directData pair0442 677 = true := by
  apply row_decoded_column integerGrams directData pair0442 pair0677
    677 pair_query0677.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair0677
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0442 pair0677
      6 61 10 62 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0442.permutations pair_query0677.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0442 pair0677
        442 677 152 2 2 3 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0442 pair_query0677
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0031 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 62 61
        64 1 32 29 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0412 ordered_query4215
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1309 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 62 10 61
        216 3 6 5 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0464 ordered_query0731
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0113 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 10 62 6
        216 3 13 12 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4097 ordered_query4160
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0246 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 62 10 6
        64 1 39 22 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4149 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1582 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0442_0896 :
    rowColumnCheck integerGrams directData pair0442 896 = true := by
  apply row_decoded_column integerGrams directData pair0442 pair0896
    896 pair_query0896.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair0896
    23865452385123749400000000000 0 (-4)
    (237938596275763475867470140900 + ((-12567602871006323440400210565) + ((-58670790496627915693334859885) + ((-58670790496627915693334859885) + (-12567602871006323440400210565)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0442 pair0896
      6 61 14 63 237938596275763475867470140900
      (-12567602871006323440400210565) (-58670790496627915693334859885) (-58670790496627915693334859885) (-12567602871006323440400210565)
      pair_query0442.permutations pair_query0896.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0442 pair0896
        442 896 152 2 2 4 14
        1 1 237938596275763475867470140900 237938596275763475867470140900
        _ _ IntegerQuarticData.holo2 pair_query0442 pair_query0896
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0032 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 63 61
        68 1 22 39 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query0416 ordered_query4282
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0919 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 63 14 61
        220 3 5 6 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query0465 ordered_query0999
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0096 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 14 63 6
        220 3 12 13 18
        (-1) (-1) (-58670790496627915693334859885) (-58670790496627915693334859885) IntegerQuarticData.mixed3
        ordered_query4101 ordered_query4227
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0229 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 63 14 6
        68 1 29 32 40
        (-1) (-1) (-12567602871006323440400210565) (-12567602871006323440400210565) IntegerQuarticData.mixed1
        ordered_query4150 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1192 (by decide +kernel))
  · exact scalar063_00

theorem coefficient_0442_1099 :
    rowColumnCheck integerGrams directData pair0442 1099 = true := by
  apply row_decoded_column integerGrams directData pair0442 pair1099
    1099 pair_query1099.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair1099
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0442 pair1099
      6 61 18 64 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0442.permutations pair_query1099.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0442 pair1099
        442 1099 152 2 2 5 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0442 pair_query1099
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0033 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 18 64 61
        6 2 3 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0420 ordered_query4349
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 64 18 61
        158 4 0 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0466 ordered_query1267
        mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 18 64 6
        158 4 4 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4105 ordered_query4294
        mixed_map158 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 64 18 6
        6 2 7 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4151 ordered_query1212
        mixed_map006 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0208 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0442_1415 :
    rowColumnCheck integerGrams directData pair0442 1415 = true := by
  apply row_decoded_column integerGrams directData pair0442 pair1415
    1415 pair_query1415.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair1415
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0442 pair1415
      6 61 25 65 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0442.permutations pair_query1415.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0442 pair1415
        442 1415 152 2 2 6 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0442 pair_query1415
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0034 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 25 65 61
        38 2 3 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0427 ordered_query4416
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 65 25 61
        190 4 0 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0467 ordered_query1736
        mixed_map190 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 25 65 6
        190 4 4 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4112 ordered_query4361
        mixed_map190 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 65 25 6
        38 2 7 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4152 ordered_query1681
        mixed_map038 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0208 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0442_1682 :
    rowColumnCheck integerGrams directData pair0442 1682 = true := by
  apply row_decoded_column integerGrams directData pair0442 pair1682
    1682 pair_query1682.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair1682
    23865452385123749400000000000 0 4
    ((-85120743424197757464970329240) + ((-3142368142823558513124668100) + ((-2028164915325061554390167280) + ((-2028164915325061554390167280) + (-3142368142823558513124668100)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0442 pair1682
      6 61 32 66 (-85120743424197757464970329240)
      (-3142368142823558513124668100) (-2028164915325061554390167280) (-2028164915325061554390167280) (-3142368142823558513124668100)
      pair_query0442.permutations pair_query1682.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0442 pair1682
        442 1682 152 2 2 7 14
        1 1 (-85120743424197757464970329240) (-85120743424197757464970329240)
        _ _ IntegerQuarticData.holo2 pair_query0442 pair_query1682
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0035 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 32 66 61
        36 2 3 16 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query0434 ordered_query4483
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0100 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 66 32 61
        188 4 0 1 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query0468 ordered_query2205
        First066Data.first066_mixed_map188 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0001 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 32 66 6
        188 4 4 5 6
        1 1 (-2028164915325061554390167280) (-2028164915325061554390167280) IntegerQuarticData.mixed4
        ordered_query4119 ordered_query4428
        First066Data.first066_mixed_map188 First066Data.first066_mixed_dim4 First066Data.first066_mixed_nums4
        entry_mixed4_0029 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 66 32 6
        36 2 7 12 28
        1 1 (-3142368142823558513124668100) (-3142368142823558513124668100) IntegerQuarticData.mixed2
        ordered_query4153 ordered_query2150
        First066Data.first066_mixed_map036 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0208 (by decide +kernel))
  · exact scalar063_05

theorem coefficient_0442_1825 :
    rowColumnCheck integerGrams directData pair0442 1825 = true := by
  apply row_decoded_column integerGrams directData pair0442 pair1825
    1825 pair_query1825.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair1825
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0442 pair1825
      6 61 37 49 0
      0 0 0 0
      pair_query0442.permutations pair_query1825.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0442 pair1825
        442 1825 152 2 2 11 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0442 pair_query1825
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0039 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 37 49 61
        141 3 2 14 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0439 ordered_query3344
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 37 61
        21 2 3 20 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query0451 ordered_query2540
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 37 49 6
        21 2 25 12 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query4124 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0712 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 49 37 6
        141 3 17 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4136 ordered_query2485
        mixed_map141 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0313 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0442_1855 :
    rowColumnCheck integerGrams directData pair0442 1855 = true := by
  apply row_decoded_column integerGrams directData pair0442 pair1855
    1855 pair_query1855.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair1855
    23865452385123749400000000000 0 (-4)
    (48051782847867806071640896320 + (11852506673156797882089775920 + (11852506673156797882089775920 + (11852506673156797882089775920 + 11852506673156797882089775920))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0442 pair1855
      6 61 38 50 48051782847867806071640896320
      11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920 11852506673156797882089775920
      pair_query0442.permutations pair_query1855.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0442 pair1855
        442 1855 152 2 2 13 14
        1 1 48051782847867806071640896320 48051782847867806071640896320
        _ _ IntegerQuarticData.holo2 pair_query0442 pair_query1855
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0041 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 38 50 61
        133 3 3 14 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0440 ordered_query3411
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 50 38 61
        29 3 3 14 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query0452 ordered_query2607
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 38 50 6
        29 3 17 10 18
        (-1) 1 (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4125 ordered_query3356
        mixed_map029 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 50 38 6
        133 3 17 10 18
        1 (-1) (-11852506673156797882089775920) 11852506673156797882089775920 IntegerQuarticData.mixed3
        ordered_query4137 ordered_query2552
        mixed_map133 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0316 (by decide +kernel))
  · exact scalar063_01

theorem coefficient_0442_1880 :
    rowColumnCheck integerGrams directData pair0442 1880 = true := by
  apply row_decoded_column integerGrams directData pair0442 pair1880
    1880 pair_query1880.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair1880
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0442 pair1880
      6 61 39 47 0
      0 0 0 0
      pair_query0442.permutations pair_query1880.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0442 pair1880
        442 1880 152 2 2 10 14
        1 (-1) 0 0
        _ _ IntegerQuarticData.holo2 pair_query0442 pair_query1880
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0038 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 47 61
        5 2 3 20 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0441 ordered_query3210
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 47 39 61
        157 3 2 14 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query0449 ordered_query2674
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 39 47 6
        157 3 17 7 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query4126 ordered_query3155
        mixed_map157 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0313 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 47 39 6
        5 2 25 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4134 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0712 (by decide +kernel))
  · exact scalar065_10

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache


namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

theorem coefficient_0442_1908 :
    rowColumnCheck integerGrams directData pair0442 1908 = true := by
  apply row_decoded_column integerGrams directData pair0442 pair1908
    1908 pair_query1908.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0442 pair1908
    23865452385123749400000000000 0 4
    ((-48051782847867806071640896320) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + ((-11852506673156797882089775920) + (-11852506673156797882089775920)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0442 pair1908
      6 61 40 48 (-48051782847867806071640896320)
      (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920) (-11852506673156797882089775920)
      pair_query0442.permutations pair_query1908.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0442 pair1908
        442 1908 152 2 2 12 14
        1 1 (-48051782847867806071640896320) (-48051782847867806071640896320)
        _ _ IntegerQuarticData.holo2 pair_query0442 pair_query1908
        holo_map152 holo_dim2 holo_nums2
        entry_holo2_0040 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 40 48 61
        13 3 3 14 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0442 ordered_query3277
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 48 40 61
        149 3 3 14 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query0450 ordered_query2741
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0068 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 40 48 6
        149 3 17 10 18
        (-1) (-1) (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4127 ordered_query3222
        mixed_map149 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0316 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 61 48 40 6
        13 3 17 10 18
        1 1 (-11852506673156797882089775920) (-11852506673156797882089775920) IntegerQuarticData.mixed3
        ordered_query4135 ordered_query2686
        mixed_map013 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0316 (by decide +kernel))
  · exact scalar063_02

theorem coefficient_0443_0194 :
    rowColumnCheck integerGrams directData pair0443 194 = true := by
  apply row_decoded_column integerGrams directData pair0443 pair0194
    194 pair_query0194.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0443 pair0194
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0443 pair0194
      6 62 2 63 0
      0 0 0 0
      pair_query0443.permutations pair_query0194.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0443 pair0194
        443 194 216 3 6 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0443 pair_query0194
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0054 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 63 62
        4 1 12 39 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query4283
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0519 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 63 2 62
        220 3 5 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0465 ordered_query0196
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0090 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 2 63 6
        220 3 11 13 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4156 ordered_query4227
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0211 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 63 2 6
        4 1 29 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4217 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1162 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0443_0443 :
    rowColumnCheck integerGrams directData pair0443 443 = true := by
  apply row_decoded_column integerGrams directData pair0443 pair0443
    443 pair_query0443.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0443 pair0443
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0443 pair0443
      6 62 6 62 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0443.permutations pair_query0443.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0443 pair0443
        443 443 216 3 6 6 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0443 pair_query0443
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 62 62
        0 0 6 62 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query4216
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0464 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 62 6 62
        216 3 6 6 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0464 ordered_query0464
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0114 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 6 62 6
        216 3 12 12 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4160 ordered_query4160
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0228 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 62 6 6
        0 0 62 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4216 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4160 (by decide +kernel))
  · exact scalar056_13

theorem coefficient_0443_0676 :
    rowColumnCheck integerGrams directData pair0443 676 = true := by
  apply row_decoded_column integerGrams directData pair0443 pair0676
    676 pair_query0676.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0443 pair0676
    23865452385123749400000000000 0 4
    ((-147178812726996483213160830450) + (16493713984452837397192752825 + (9364787608797905409387662400 + (9364787608797905409387662400 + 16493713984452837397192752825))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0443 pair0676
      6 62 10 61 (-147178812726996483213160830450)
      16493713984452837397192752825 9364787608797905409387662400 9364787608797905409387662400 16493713984452837397192752825
      pair_query0443.permutations pair_query0676.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0443 pair0676
        443 676 216 3 6 5 9
        (-1) (-1) (-147178812726996483213160830450) (-147178812726996483213160830450)
        _ _ IntegerQuarticData.holo3 pair_query0443 pair_query0676
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 10 61 62
        64 1 32 39 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query0412 ordered_query4149
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 61 10 62
        152 2 2 3 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query0463 ordered_query0732
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0059 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 10 61 6
        152 2 12 11 28
        1 1 9364787608797905409387662400 9364787608797905409387662400 IntegerQuarticData.mixed2
        ordered_query4164 ordered_query4093
        First066Data.first066_mixed_map152 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0347 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 61 10 6
        64 1 29 22 40
        (-1) (-1) 16493713984452837397192752825 16493713984452837397192752825 IntegerQuarticData.mixed1
        ordered_query4215 ordered_query0676
        mixed_map064 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1182 (by decide +kernel))
  · exact scalar036_01

theorem coefficient_0443_0785 :
    rowColumnCheck integerGrams directData pair0443 785 = true := by
  apply row_decoded_column integerGrams directData pair0443 pair0785
    785 pair_query0785.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0443 pair0785
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0443 pair0785
      6 62 12 59 0
      0 0 0 0
      pair_query0443.permutations pair_query0785.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0443 pair0785
        443 785 216 3 6 1 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0443 pair_query0785
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0055 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 12 59 62
        204 2 21 7 28
        (-1) 1 0 0 IntegerQuarticData.mixed2
        ordered_query0414 ordered_query4015
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0595 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 59 12 62
        20 2 3 9 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query0461 ordered_query0866
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0093 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 12 59 6
        20 2 18 12 28
        1 1 0 0 IntegerQuarticData.mixed2
        ordered_query4166 ordered_query3959
        First066Data.first066_mixed_map020 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0516 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 59 12 6
        204 2 16 24 28
        1 (-1) 0 0 IntegerQuarticData.mixed2
        ordered_query4213 ordered_query0810
        mixed_map204 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0472 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0443_0840 :
    rowColumnCheck integerGrams directData pair0443 840 = true := by
  apply row_decoded_column integerGrams directData pair0443 pair0840
    840 pair_query0840.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0443 pair0840
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-2556943669287072203584182165) + ((-23290947369021169875057275970) + ((-23290947369021169875057275970) + (-2556943669287072203584182165)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0443 pair0840
      6 62 13 60 147157591617111481757282916270
      (-2556943669287072203584182165) (-23290947369021169875057275970) (-23290947369021169875057275970) (-2556943669287072203584182165)
      pair_query0443.permutations pair_query0840.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0443 pair0840
        443 840 216 3 6 3 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0443 pair_query0840
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0057 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 13 60 62
        196 2 22 7 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0415 ordered_query4082
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0623 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 60 13 62
        28 3 3 6 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0462 ordered_query0933
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 13 60 6
        28 3 12 10 18
        1 1 (-23290947369021169875057275970) (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4167 ordered_query4026
        mixed_map028 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 60 13 6
        196 2 16 27 28
        1 1 (-2556943669287072203584182165) (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4214 ordered_query0877
        mixed_map196 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0475 (by decide +kernel))
  · exact scalar056_02

theorem coefficient_0443_0890 :
    rowColumnCheck integerGrams directData pair0443 890 = true := by
  apply row_decoded_column integerGrams directData pair0443 pair0890
    890 pair_query0890.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0443 pair0890
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0443 pair0890
      6 62 14 57 0
      0 0 0 0
      pair_query0443.permutations pair_query0890.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0443 pair0890
        443 890 216 3 6 2 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0443 pair_query0890
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0056 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 14 57 62
        68 1 22 9 40
        (-1) 1 0 0 IntegerQuarticData.mixed1
        ordered_query0416 ordered_query3881
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0889 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 57 14 62
        156 3 2 6 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query0459 ordered_query1000
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0042 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 14 57 6
        156 3 12 7 18
        1 1 0 0 IntegerQuarticData.mixed3
        ordered_query4168 ordered_query3825
        mixed_map156 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0223 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 57 14 6
        68 1 19 32 40
        1 (-1) 0 0 IntegerQuarticData.mixed1
        ordered_query4211 ordered_query0944
        mixed_map068 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0792 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0443_0943 :
    rowColumnCheck integerGrams directData pair0443 943 = true := by
  apply row_decoded_column integerGrams directData pair0443 pair0943
    943 pair_query0943.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0443 pair0943
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0443 pair0943
      6 62 15 58 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0443.permutations pair_query0943.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0443 pair0943
        443 943 216 3 6 4 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0443 pair_query0943
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0058 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 15 58 62
        76 2 22 7 28
        (-1) 1 (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0417 ordered_query3948
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0623 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 58 15 62
        148 3 3 6 18
        (-1) 1 (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0460 ordered_query1067
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0060 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 15 58 6
        148 3 12 10 18
        1 (-1) (-23290947369021169875057275970) 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4169 ordered_query3892
        mixed_map148 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0226 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 58 15 6
        76 2 16 27 28
        1 (-1) (-2556943669287072203584182165) 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4212 ordered_query1011
        mixed_map076 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0475 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0443_1886 :
    rowColumnCheck integerGrams directData pair0443 1886 = true := by
  apply row_decoded_column integerGrams directData pair0443 pair1886
    1886 pair_query1886.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0443 pair1886
    23865452385123749400000000000 0 4
    ((-147157591617111481757282916270) + (2556943669287072203584182165 + (23290947369021169875057275970 + (23290947369021169875057275970 + 2556943669287072203584182165))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0443 pair1886
      6 62 39 53 (-147157591617111481757282916270)
      2556943669287072203584182165 23290947369021169875057275970 23290947369021169875057275970 2556943669287072203584182165
      pair_query0443.permutations pair_query1886.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0443 pair1886
        443 1886 216 3 6 8 9
        (-1) (-1) (-147157591617111481757282916270) (-147157591617111481757282916270)
        _ _ IntegerQuarticData.holo3 pair_query0443 pair_query1886
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0062 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 39 53 62
        5 2 3 23 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query0441 ordered_query3613
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 53 39 62
        221 3 5 14 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query0455 ordered_query2675
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 39 53 6
        221 3 17 13 18
        (-1) (-1) 23290947369021169875057275970 23290947369021169875057275970 IntegerQuarticData.mixed3
        ordered_query4193 ordered_query3557
        mixed_map221 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0319 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 53 39 6
        5 2 26 12 28
        1 1 2556943669287072203584182165 2556943669287072203584182165 IntegerQuarticData.mixed2
        ordered_query4207 ordered_query2619
        mixed_map005 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0740 (by decide +kernel))
  · exact scalar056_06

theorem coefficient_0443_1984 :
    rowColumnCheck integerGrams directData pair0443 1984 = true := by
  apply row_decoded_column integerGrams directData pair0443 pair1984
    1984 pair_query1984.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0443 pair1984
    23865452385123749400000000000 0 (-4)
    (147157591617111481757282916270 + ((-23290947369021169875057275970) + ((-2556943669287072203584182165) + ((-2556943669287072203584182165) + (-23290947369021169875057275970)))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0443 pair1984
      6 62 43 49 147157591617111481757282916270
      (-23290947369021169875057275970) (-2556943669287072203584182165) (-2556943669287072203584182165) (-23290947369021169875057275970)
      pair_query0443.permutations pair_query1984.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0443 pair1984
        443 1984 216 3 6 7 9
        (-1) (-1) 147157591617111481757282916270 147157591617111481757282916270
        _ _ IntegerQuarticData.holo3 pair_query0443 pair_query1984
        holo_map216 holo_dim3 holo_nums3
        entry_holo3_0061 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 43 49 62
        205 3 5 14 18
        (-1) 1 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query0445 ordered_query3345
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0104 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 49 43 62
        21 2 3 23 28
        1 (-1) 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query0451 ordered_query2943
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0107 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 43 49 6
        21 2 26 12 28
        (-1) 1 2556943669287072203584182165 (-2556943669287072203584182165) IntegerQuarticData.mixed2
        ordered_query4197 ordered_query3289
        mixed_map021 First066Data.first066_mixed_dim2 First066Data.first066_mixed_nums2
        entry_mixed2_0740 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 62 49 43 6
        205 3 17 13 18
        1 (-1) 23290947369021169875057275970 (-23290947369021169875057275970) IntegerQuarticData.mixed3
        ordered_query4203 ordered_query2887
        mixed_map205 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0319 (by decide +kernel))
  · exact scalar056_01

theorem coefficient_0444_0193 :
    rowColumnCheck integerGrams directData pair0444 193 = true := by
  apply row_decoded_column integerGrams directData pair0444 pair0193
    193 pair_query0193.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0444 pair0193
    23865452385123749400000000000 0 0
    (0 + (0 + (0 + (0 + 0))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0444 pair0193
      6 63 2 62 0
      0 0 0 0
      pair_query0444.permutations pair_query0193.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0444 pair0193
        444 193 220 3 5 0 9
        (-1) 1 0 0
        _ _ IntegerQuarticData.holo3 pair_query0444 pair_query0193
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0045 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 2 62 63
        4 1 12 29 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query0404 ordered_query4217
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_0509 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 62 2 63
        216 3 6 0 18
        (-1) 1 0 0 IntegerQuarticData.mixed3
        ordered_query0464 ordered_query0197
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0108 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 2 62 6
        216 3 11 12 18
        1 (-1) 0 0 IntegerQuarticData.mixed3
        ordered_query4223 ordered_query4160
        mixed_map216 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0210 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 62 2 6
        4 1 39 2 40
        1 1 0 0 IntegerQuarticData.mixed1
        ordered_query4283 ordered_query0140
        mixed_map004 First066Data.first066_mixed_dim1 First066Data.first066_mixed_nums1
        entry_mixed1_1562 (by decide +kernel))
  · exact scalar065_10

theorem coefficient_0444_0444 :
    rowColumnCheck integerGrams directData pair0444 444 = true := by
  apply row_decoded_column integerGrams directData pair0444 pair0444
    444 pair_query0444.decode
  apply row_coefficient_of_phase_gram_values integerGrams directData pair0444 pair0444
    23865452385123749400000000000 16 4
    (152726873094396578922040766670 + (5690296604711284224740761680 + (61138981158832922714238854985 + (61138981158832922714238854985 + 5690296604711284224740761680))))
  · rfl
  · decide +kernel
  · decide +kernel
  · exact row_gram_two_two_values integerGrams directData pair0444 pair0444
      6 63 6 63 152726873094396578922040766670
      5690296604711284224740761680 61138981158832922714238854985 61138981158832922714238854985 5690296604711284224740761680
      pair_query0444.permutations pair_query0444.permutations
      (row_hnum_of_cached_queries integerGrams directData pair0444 pair0444
        444 444 220 3 5 5 9
        (-1) (-1) 152726873094396578922040766670 152726873094396578922040766670
        _ _ IntegerQuarticData.holo3 pair_query0444 pair_query0444
        holo_map220 holo_dim3 holo_nums3
        entry_holo3_0050 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 6 63 63
        0 0 6 63 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query0408 ordered_query4284
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_0465 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 6 63 6 63
        220 3 5 5 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query0465 ordered_query0465
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0095 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 6 63 6
        220 3 13 13 18
        (-1) (-1) 61138981158832922714238854985 61138981158832922714238854985 IntegerQuarticData.mixed3
        ordered_query4227 ordered_query4227
        mixed_map220 First066Data.first066_mixed_dim3 First066Data.first066_mixed_nums3
        entry_mixed3_0247 (by decide +kernel))
      (row_knum_of_cached_queries integerGrams directData 63 63 6 6
        0 0 63 6 67
        1 1 5690296604711284224740761680 5690296604711284224740761680 IntegerQuarticData.mixed0
        ordered_query4284 ordered_query0408
        First066Data.first066_mixed_map000 First066Data.first066_mixed_dim0 First066Data.first066_mixed_nums0
        entry_mixed0_4227 (by decide +kernel))
  · exact scalar056_13

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
