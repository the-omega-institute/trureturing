/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd95And884
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd95And884
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Result.fiberBound; premises=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd95And884.check_95_884
   digest: Checked best-response replay bounds for specified dense normal selection masks. -/
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
open private Mask OrbitCover Certificate dense rows representatives swapMask normal key selected eligible countBetween countBetween_swap from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate
open Finset
open scoped BigOperators


def hint_95_884 : Hint V := .split 6 [(3, .split 0 [(9, .split 10 []), (10, .split 9 []), (12, .split 9 []), (8, .split 9 [])]), (5, .split 0 [(9, .split 10 []), (10, .split 9 []), (12, .split 9 []), (8, .split 9 [])]), (10, .split 0 [(9, .split 10 []), (10, .split 9 [(10, .split 12 []), (15, .split 10 [])]), (12, .split 9 [(12, .split 10 []), (15, .split 10 [])]), (8, .split 9 [])]), (12, .split 0 [(9, .split 10 []), (10, .split 9 [(10, .split 10 []), (15, .split 10 [])]), (12, .split 9 [(12, .split 10 []), (15, .split 10 [])]), (8, .split 9 [])]), (15, .split 9 [(3, .split 10 []), (5, .split 12 []), (10, .split 10 [(6, .split 0 []), (9, .split 0 []), (12, .split 0 []), (15, .split 12 []), (8, .split 0 []), (14, .split 12 [])]), (12, .split 12 [(6, .split 10 []), (9, .split 10 []), (10, .split 10 []), (15, .split 10 []), (8, .split 10 []), (14, .split 10 [])]), (15, .split 10 [(15, .split 12 [])]), (1, .split 10 []), (8, .split 10 [(6, .split 0 []), (9, .split 0 []), (12, .split 0 []), (15, .split 0 []), (8, .split 0 []), (14, .split 0 [])]), (11, .split 10 []), (13, .split 12 [])]), (2, .split 0 [(9, .split 10 []), (10, .split 9 []), (12, .split 9 []), (8, .split 9 [])]), (4, .split 0 [(9, .split 10 []), (10, .split 9 []), (12, .split 9 []), (8, .split 9 [])]), (7, .split 0 [(9, .split 10 []), (10, .split 9 []), (12, .split 9 []), (8, .split 9 [])]), (14, .split 0 [(3, .split 10 []), (5, .split 12 []), (6, .split 10 []), (9, .split 10 []), (10, .split 9 [(10, .split 10 [(14, .split 12 [])]), (15, .split 10 [])]), (12, .split 9 [(12, .split 10 [(14, .split 12 [])]), (15, .split 10 [])]), (8, .split 9 [])])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_95_884 : hintedCheck 95 884 true hint_95_884 = true := by decide +kernel

end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
