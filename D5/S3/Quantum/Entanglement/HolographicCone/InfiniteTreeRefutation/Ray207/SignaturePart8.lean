/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/SignaturePart8
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/SignaturePart8
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Signature certificate branch 8 -/

/- Derived from the preserved ER111 proof by this project.
   ER207 data: He, Hubeny and Rota, JHEP 06 (2025) 055. -/

module

import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.GraphModel
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Ray207.CertificateData
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Ray207.SignaturePart2
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Ray207.SignaturePart7

/-! Signature certificate branch 8 -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.privateModule false
set_option maxRecDepth 10000
set_option linter.style.longLine.maxLineLength 700
open scoped BigOperators
open D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.Ray207

/-! Exhaustive DPLL subtree. -/

set_option maxHeartbeats 8000000 in
-- Elaborate the nested Boolean branches and their forced assignments.
private def SignaturePart8 : DpllTree :=
(.branch 111 SignaturePart2 SignaturePart7)

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.Ray207
