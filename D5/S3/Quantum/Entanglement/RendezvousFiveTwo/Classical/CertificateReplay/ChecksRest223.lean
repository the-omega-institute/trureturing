/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest223
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest223
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Result.fiberBound; premises=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest223.check_223_510,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest223.check_223_830,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest223.check_223_878,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest223.check_223_886,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest223.check_223_894,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest223.check_223_895,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest223.check_223_1022,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest223.check_223_1023
   digest: Checked best-response replay bounds for specified dense normal selection masks. -/
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
open private Mask OrbitCover Certificate dense rows representatives swapMask normal key selected eligible countBetween countBetween_swap from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate
open Finset
open scoped BigOperators


def hint_223_510 : Hint V := .split 1 []

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_223_510 : hintedCheck 223 510 false hint_223_510 = true := by decide +kernel


def hint_223_830 : Hint V := .split 0 [(9, .split 1 []), (1, .split 1 [(11, .split 9 []), (13, .split 9 [])]), (8, .split 1 [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_223_830 : hintedCheck 223 830 false hint_223_830 = true := by decide +kernel


def hint_223_878 : Hint V := .split 0 [(3, .split 1 [(13, .split 5 [])]), (5, .split 1 [(13, .split 5 [])]), (9, .split 1 [(13, .split 5 [])]), (1, .split 1 [(13, .split 5 [])])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_223_878 : hintedCheck 223 878 false hint_223_878 = true := by decide +kernel


def hint_223_886 : Hint V := .split 0 [(5, .split 1 [(13, .split 9 [])]), (1, .split 1 [(13, .split 9 [])]), (8, .split 1 [(13, .split 9 [])])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_223_886 : hintedCheck 223 886 false hint_223_886 = true := by decide +kernel


def hint_223_894 : Hint V := .split 0 [(6, .split 10 []), (10, .split 6 []), (12, .split 6 [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_223_894 : hintedCheck 223 894 true hint_223_894 = true := by decide +kernel


def hint_223_895 : Hint V := .leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_223_895 : hintedCheck 223 895 false hint_223_895 = true := by decide +kernel


def hint_223_1022 : Hint V := .split 1 []

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_223_1022 : hintedCheck 223 1022 false hint_223_1022 = true := by decide +kernel


def hint_223_1023 : Hint V := .leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_223_1023 : hintedCheck 223 1023 false hint_223_1023 = true := by decide +kernel

end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
