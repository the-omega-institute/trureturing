/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest254
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest254
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Result.fiberBound; premises=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest254.check_254_510,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest254.check_254_511,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest254.check_254_990,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest254.check_254_991,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest254.check_254_1006,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest254.check_254_1007,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest254.check_254_1022,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest254.check_254_1023
   digest: Checked best-response replay bounds for specified dense normal selection masks. -/
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
open private Mask OrbitCover Certificate dense rows representatives swapMask normal key selected eligible countBetween countBetween_swap from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate
open Finset
open scoped BigOperators


def hint_254_510 : Hint V := .split 1 []

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_254_510 : hintedCheck 254 510 false hint_254_510 = true := by decide +kernel


def hint_254_511 : Hint V := .leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_254_511 : hintedCheck 254 511 false hint_254_511 = true := by decide +kernel


def hint_254_990 : Hint V := .split 1 []

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_254_990 : hintedCheck 254 990 false hint_254_990 = true := by decide +kernel


def hint_254_991 : Hint V := .leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_254_991 : hintedCheck 254 991 false hint_254_991 = true := by decide +kernel


def hint_254_1006 : Hint V := .split 0 []

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_254_1006 : hintedCheck 254 1006 false hint_254_1006 = true := by decide +kernel


def hint_254_1007 : Hint V := .leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_254_1007 : hintedCheck 254 1007 false hint_254_1007 = true := by decide +kernel


def hint_254_1022 : Hint V := .split 0 []

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_254_1022 : hintedCheck 254 1022 false hint_254_1022 = true := by decide +kernel


def hint_254_1023 : Hint V := .leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_254_1023 : hintedCheck 254 1023 false hint_254_1023 = true := by decide +kernel

end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
