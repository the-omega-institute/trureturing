/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd119And1008
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd119And1008
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Result.fiberBound; premises=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd119And1008.check_119_1008
   digest: Checked best-response replay bounds for specified dense normal selection masks. -/
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
open private Mask OrbitCover Certificate dense rows representatives swapMask normal key selected eligible countBetween countBetween_swap from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate
open Finset
open scoped BigOperators


def hint_119_1008 : Hint V := .split 3 [(5, .split 0 [(1, .split 2 []), (2, .split 1 []), (4, .split 1 []), (8, .split 1 [])]), (6, .split 0 [(1, .split 2 []), (2, .split 1 []), (4, .split 1 []), (8, .split 1 [])]), (9, .split 0 [(1, .split 2 []), (2, .split 1 []), (4, .split 1 []), (8, .split 1 [])]), (10, .split 0 [(1, .split 2 []), (2, .split 1 []), (4, .split 1 []), (8, .split 1 [])]), (15, .split 0 [(1, .split 2 []), (2, .split 1 []), (4, .split 1 []), (8, .split 1 [])]), (1, .split 0 [(1, .split 2 [(1, .split 4 []), (7, .split 1 [])]), (2, .split 1 [(2, .split 2 []), (7, .split 2 [])]), (4, .split 1 []), (8, .split 1 [])]), (2, .split 0 [(1, .split 1 [(2, .split 2 []), (7, .split 2 [])]), (2, .split 1 [(2, .split 4 []), (7, .split 2 [])]), (4, .split 1 []), (8, .split 1 [])]), (7, .split 4 [(5, .split 1 []), (6, .split 2 []), (12, .split 1 []), (1, .split 1 [(3, .split 2 []), (2, .split 2 []), (4, .split 2 []), (7, .split 2 []), (8, .split 2 []), (11, .split 2 [])]), (2, .split 2 [(3, .split 1 []), (1, .split 1 []), (4, .split 1 []), (7, .split 1 []), (8, .split 1 []), (11, .split 1 [])]), (7, .split 1 [(7, .split 2 [])]), (8, .split 1 [(3, .split 2 []), (2, .split 2 []), (4, .split 2 []), (7, .split 2 []), (8, .split 0 []), (11, .split 2 [])]), (13, .split 1 []), (14, .split 2 [])]), (11, .split 0 [(3, .split 1 []), (5, .split 1 []), (6, .split 2 []), (1, .split 1 [(7, .split 2 []), (11, .split 2 [])]), (2, .split 2 [(7, .split 1 []), (11, .split 1 [])]), (4, .split 1 []), (8, .split 1 [])])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_119_1008 : hintedCheck 119 1008 false hint_119_1008 = true := by decide +kernel

end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
