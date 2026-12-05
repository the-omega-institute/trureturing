/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd63And972
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd63And972
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Result.fiberBound; premises=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd63And972.check_63_972
   digest: Checked best-response replay bounds for specified dense normal selection masks. -/
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
open private Mask OrbitCover Certificate dense rows representatives swapMask normal key selected eligible countBetween countBetween_swap from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate
open Finset
open scoped BigOperators


def hint_63_972 : Hint V := .split 0 [(9, .split 10 [(3, .split 12 [(13, .split 9 [])]), (6, .split 12 [(13, .split 9 [])]), (9, .split 12 [(9, .split 8 [(9, .split 9 []), (13, .split 9 [])]), (13, .split 9 [(11, .split 8 []), (13, .split 8 [])])]), (12, .split 12 [(13, .split 9 [])]), (15, .split 12 [(13, .split 9 [])]), (2, .split 12 [(13, .split 9 [])]), (8, .split 12 [(13, .split 9 [])]), (11, .split 8 [(13, .split 12 [])]), (14, .split 12 [(13, .split 9 [])])]), (10, .split 9 [(3, .split 12 [(14, .split 10 [])]), (5, .split 12 [(14, .split 10 [])]), (10, .split 12 [(10, .split 8 [(10, .split 10 []), (14, .split 10 [])]), (14, .split 10 [(11, .split 8 []), (14, .split 8 [])])]), (12, .split 12 [(14, .split 10 [])]), (15, .split 12 [(14, .split 10 [])]), (1, .split 12 [(14, .split 10 [])]), (8, .split 12 [(14, .split 10 [])]), (11, .split 8 [(14, .split 12 [])]), (13, .split 12 [(14, .split 10 [])])]), (12, .split 9 [(3, .split 8 [(14, .split 10 [])]), (5, .split 8 [(14, .split 10 [])]), (10, .split 8 [(14, .split 10 [])]), (12, .split 8 [(12, .split 10 [(12, .split 12 []), (15, .split 12 [])]), (14, .split 10 [])]), (15, .split 12 [(15, .split 10 []), (14, .split 10 [])]), (1, .split 8 [(14, .split 10 [])]), (8, .split 8 [(14, .split 10 [])]), (11, .split 8 [(14, .split 10 [])]), (13, .split 8 [(14, .split 10 [])])]), (8, .split 9 [(3, .split 12 [(14, .split 10 [])]), (5, .split 12 [(14, .split 10 [])]), (10, .split 12 [(14, .split 10 [])]), (12, .split 12 [(14, .split 10 [])]), (15, .split 12 [(14, .split 10 [])]), (1, .split 12 [(14, .split 10 [])]), (8, .split 12 [(8, .split 10 [(8, .split 8 []), (11, .split 8 [])]), (14, .split 10 [])]), (11, .split 8 [(11, .split 10 []), (14, .split 10 [])]), (13, .split 12 [(14, .split 10 [])])])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_63_972 : hintedCheck 63 972 true hint_63_972 = true := by decide +kernel

end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
