/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/SignatureProof
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/SignatureProof
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Assembly of the signature certificate -/

/- Derived from the preserved ER111 proof by this project.
   ER207 data: He, Hubeny and Rota, JHEP 06 (2025) 055. -/

module

import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.GraphModel
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Ray207.CertificateData
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Ray207.SignaturePart0
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Ray207.SignaturePart9

/-! Assembly of the signature certificate -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.privateModule false
set_option maxRecDepth 10000
set_option linter.style.longLine.maxLineLength 700
open scoped BigOperators
open D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.Ray207

/-! Complete DPLL enumeration of all bulk signatures. -/

set_option maxHeartbeats 8000000 in
-- Elaborate the nested Boolean branches and their forced assignments.
private def signatureProof : DpllTree :=
(.units [(0, 0, false), (8, 1, false), (16, 2, false), (24, 3, false), (32, 4, false), (40, 5, false), (48, 6, false), (64, 8, false), (72,
9, false), (80, 10, false), (96, 12, false), (104, 13, false), (112, 14, false), (128, 16, false), (136, 17, false), (144, 18, false), (152,
19, false), (160, 20, false), (176, 22, false), (192, 24, false), (200, 25, false), (208, 26, false), (224, 28, false), (256, 32, false),
(264, 33, false), (272, 34, false), (280, 35, false), (288, 36, false), (296, 37, false), (304, 38, false), (320, 40, false), (328, 41,
false), (352, 44, false), (384, 48, false), (392, 49, false), (400, 50, false), (416, 52, false), (448, 56, false), (512, 64, false), (520,
65, false), (528, 66, false), (536, 67, false), (544, 68, false), (552, 69, false), (560, 70, false), (576, 72, false), (584, 73, false),
(592, 74, false), (608, 76, false), (640, 80, false), (648, 81, false), (656, 82, false), (704, 88, false), (768, 96, false), (776, 97,
false), (784, 98, false), (800, 100, false), (1, 127, true)] (.branch 63 SignaturePart0 SignaturePart9))

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.Ray207
