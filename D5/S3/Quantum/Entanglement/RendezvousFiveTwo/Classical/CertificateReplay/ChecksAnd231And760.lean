/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd231And760
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd231And760
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Result.fiberBound; premises=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd231And760.check_231_760
   digest: Checked best-response replay bounds for specified dense normal selection masks. -/
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
open private Mask OrbitCover Certificate dense rows representatives swapMask normal key selected eligible countBetween countBetween_swap from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate
open Finset
open scoped BigOperators


def hint_231_760 : Hint V := .split 1 [(3, .split 0 [(3, .split 10 [(3, .split 2 []), (11, .split 3 [])]), (6, .split 10 []), (10, .split 3 []), (2, .split 10 [(2, .split 3 []), (11, .split 3 [])])]), (5, .split 0 [(3, .split 10 []), (6, .split 10 []), (10, .split 3 []), (2, .split 10 [])]), (9, .split 0 [(3, .split 10 []), (6, .split 10 []), (10, .split 3 []), (2, .split 10 [])]), (2, .split 0 [(3, .split 10 [(3, .split 3 []), (11, .split 3 [])]), (6, .split 10 []), (10, .split 3 []), (2, .split 10 [(2, .split 3 []), (11, .split 3 [])])]), (4, .split 0 [(3, .split 10 []), (6, .split 10 []), (10, .split 3 []), (2, .split 10 [])]), (7, .split 0 [(3, .split 10 [(3, .split 3 [(7, .split 2 [])]), (11, .split 3 [])]), (6, .split 10 []), (9, .split 3 []), (10, .split 3 []), (1, .split 3 []), (2, .split 10 [(2, .split 3 [(7, .split 2 [])]), (11, .split 3 [])]), (8, .split 2 [])]), (8, .split 0 [(3, .split 10 []), (6, .split 10 []), (10, .split 3 []), (2, .split 10 [])]), (11, .split 10 [(3, .split 3 [(6, .split 0 []), (10, .split 0 []), (1, .split 0 []), (2, .split 0 []), (7, .split 2 []), (11, .split 2 [])]), (6, .split 3 [(6, .split 0 []), (10, .split 0 []), (1, .split 0 []), (2, .split 0 []), (7, .split 0 []), (11, .split 0 [])]), (9, .split 3 []), (12, .split 3 []), (15, .split 3 []), (2, .split 2 [(3, .split 0 []), (6, .split 0 []), (10, .split 0 []), (1, .split 0 []), (7, .split 3 []), (11, .split 3 [])]), (8, .split 2 []), (11, .split 3 [(11, .split 2 [])]), (14, .split 2 [])]), (13, .split 0 [(3, .split 10 []), (6, .split 10 []), (10, .split 3 []), (2, .split 10 [])])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_231_760 : hintedCheck 231 760 false hint_231_760 = true := by decide +kernel

end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
