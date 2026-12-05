/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd79And956
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd79And956
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Result.fiberBound; premises=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd79And956.check_79_956
   digest: Checked best-response replay bounds for specified dense normal selection masks. -/
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
open private Mask OrbitCover Certificate dense rows representatives swapMask normal key selected eligible countBetween countBetween_swap from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate
open Finset
open scoped BigOperators


def hint_79_956 : Hint V := .split 0 [(3, .split 5 [(15, .split 6 [])]), (5, .split 5 [(15, .split 6 [])]), (6, .split 5 [(15, .split 6 [])]), (9, .split 5 [(15, .split 6 [])]), (10, .split 6 [(15, .split 5 [])]), (12, .split 5 [(3, .split 6 []), (6, .split 6 []), (9, .split 6 []), (12, .split 6 [(12, .split 9 []), (14, .split 12 [])]), (15, .split 6 []), (1, .split 6 []), (4, .split 6 []), (7, .split 6 []), (13, .split 9 [])])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_79_956 : hintedCheck 79 956 true hint_79_956 = true := by decide +kernel

end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
