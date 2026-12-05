/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd95And980
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd95And980
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Result.fiberBound; premises=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd95And980.check_95_980
   digest: Checked best-response replay bounds for specified dense normal selection masks. -/
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
open private Mask OrbitCover Certificate dense rows representatives swapMask normal key selected eligible countBetween countBetween_swap from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate
open Finset
open scoped BigOperators


def hint_95_980 : Hint V := .split 6 [(3, .split 0 [(3, .split 2 [(7, .split 4 [])]), (1, .split 1 [(7, .split 4 [])]), (2, .split 1 [(7, .split 4 [])]), (4, .split 1 [(7, .split 4 [])]), (8, .split 1 [(7, .split 4 [])])]), (5, .split 0 [(5, .split 4 [(7, .split 2 [])]), (1, .split 1 [(7, .split 4 [])]), (2, .split 1 [(7, .split 4 [])]), (4, .split 1 [(7, .split 4 [])]), (8, .split 1 [(7, .split 4 [])])]), (10, .split 0 [(1, .split 1 [(7, .split 4 [])]), (2, .split 1 [(7, .split 4 [])]), (4, .split 1 [(7, .split 4 [])]), (8, .split 1 [(7, .split 4 [])])]), (12, .split 0 [(1, .split 1 [(7, .split 4 [])]), (2, .split 1 [(7, .split 4 [])]), (4, .split 1 [(7, .split 4 [])]), (8, .split 1 [(7, .split 4 [])])]), (15, .split 0 [(1, .split 1 [(7, .split 4 [])]), (2, .split 1 [(7, .split 4 [])]), (4, .split 1 [(7, .split 4 [])]), (8, .split 1 [(7, .split 4 [])])]), (2, .split 0 [(3, .split 2 [(7, .split 4 [])]), (5, .split 4 []), (6, .split 4 []), (1, .split 1 [(7, .split 4 [])]), (2, .split 1 [(2, .split 4 []), (7, .split 4 [])]), (4, .split 1 [(4, .split 4 []), (7, .split 4 [])]), (8, .split 1 [(7, .split 4 [])])]), (4, .split 0 [(3, .split 2 []), (5, .split 2 [(4, .split 4 [])]), (6, .split 2 []), (1, .split 1 [(7, .split 4 [])]), (2, .split 1 [(2, .split 4 []), (7, .split 4 [])]), (4, .split 1 [(4, .split 2 []), (7, .split 2 [])]), (8, .split 1 [(7, .split 4 [])])]), (7, .split 1 [(3, .split 2 []), (5, .split 2 []), (9, .split 2 []), (2, .split 2 []), (4, .split 4 []), (7, .split 2 [(7, .split 4 [])]), (8, .split 2 [(8, .split 4 [])]), (11, .split 2 []), (13, .split 2 [])]), (14, .split 1 [(3, .split 2 []), (5, .split 4 []), (9, .split 2 []), (2, .split 2 [(14, .split 4 [])]), (4, .split 4 [(14, .split 2 [])]), (7, .split 2 [(14, .split 4 [])]), (8, .split 0 [(6, .split 4 [])]), (11, .split 2 []), (13, .split 2 [])])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_95_980 : hintedCheck 95 980 false hint_95_980 = true := by decide +kernel

end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
