/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest511
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest511
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Result.fiberBound; premises=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest511.check_511_511,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest511.check_511_767,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest511.check_511_1016,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest511.check_511_1017,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest511.check_511_1019,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest511.check_511_1023
   digest: Checked best-response replay bounds for specified dense normal selection masks. -/
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
open private Mask OrbitCover Certificate dense rows representatives swapMask normal key selected eligible countBetween countBetween_swap from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate
open Finset
open scoped BigOperators


def hint_511_511 : Hint V := .leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_511_511 : hintedCheck 511 511 false hint_511_511 = true := by decide +kernel


def hint_511_767 : Hint V := .leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_511_767 : hintedCheck 511 767 false hint_511_767 = true := by decide +kernel


def hint_511_1016 : Hint V := .split 12 []

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_511_1016 : hintedCheck 511 1016 true hint_511_1016 = true := by decide +kernel


def hint_511_1017 : Hint V := .split 12 []

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_511_1017 : hintedCheck 511 1017 true hint_511_1017 = true := by decide +kernel


def hint_511_1019 : Hint V := .split 0 []

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_511_1019 : hintedCheck 511 1019 false hint_511_1019 = true := by decide +kernel


def hint_511_1023 : Hint V := .split 0 []

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_511_1023 : hintedCheck 511 1023 false hint_511_1023 = true := by decide +kernel

end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
