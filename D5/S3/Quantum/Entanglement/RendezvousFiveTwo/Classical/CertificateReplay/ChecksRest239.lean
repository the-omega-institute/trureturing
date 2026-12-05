/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Result.fiberBound; premises=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239.check_239_764,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239.check_239_765,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239.check_239_766,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239.check_239_767,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239.check_239_956,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239.check_239_957,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239.check_239_958,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239.check_239_959,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239.check_239_1004,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239.check_239_1005,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239.check_239_1006,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239.check_239_1007,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239.check_239_1013,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239.check_239_1014,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239.check_239_1015,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239.check_239_1016,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239.check_239_1017,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239.check_239_1018,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239.check_239_1019,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239.check_239_1020,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239.check_239_1021,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239.check_239_1022,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239.check_239_1023
   digest: Checked best-response replay bounds for specified dense normal selection masks. -/
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
open private Mask OrbitCover Certificate dense rows representatives swapMask normal key selected eligible countBetween countBetween_swap from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate
open Finset
open scoped BigOperators


def hint_239_764 : Hint V := .split 0 [(3, .split 1 [(11, .split 2 [])]), (2, .split 1 [(11, .split 2 [])]), (8, .split 1 [(11, .split 2 [])])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_239_764 : hintedCheck 239 764 false hint_239_764 = true := by decide +kernel


def hint_239_765 : Hint V := .split 0 []

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_239_765 : hintedCheck 239 765 false hint_239_765 = true := by decide +kernel


def hint_239_766 : Hint V := .split 1 []

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_239_766 : hintedCheck 239 766 false hint_239_766 = true := by decide +kernel


def hint_239_767 : Hint V := .leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_239_767 : hintedCheck 239 767 false hint_239_767 = true := by decide +kernel


def hint_239_956 : Hint V := .split 0 [(6, .split 5 [(13, .split 12 [])]), (9, .split 5 [(13, .split 12 [])]), (12, .split 5 [(13, .split 12 [])])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_239_956 : hintedCheck 239 956 true hint_239_956 = true := by decide +kernel


def hint_239_957 : Hint V := .split 0 []

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_239_957 : hintedCheck 239 957 false hint_239_957 = true := by decide +kernel


def hint_239_958 : Hint V := .split 1 []

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_239_958 : hintedCheck 239 958 false hint_239_958 = true := by decide +kernel


def hint_239_959 : Hint V := .leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_239_959 : hintedCheck 239 959 false hint_239_959 = true := by decide +kernel


def hint_239_1004 : Hint V := .split 0 [(3, .split 2 [(7, .split 1 [])]), (1, .split 2 [(7, .split 1 [])]), (4, .split 2 [(7, .split 1 [])])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_239_1004 : hintedCheck 239 1004 false hint_239_1004 = true := by decide +kernel


def hint_239_1005 : Hint V := .split 2 []

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_239_1005 : hintedCheck 239 1005 false hint_239_1005 = true := by decide +kernel


def hint_239_1006 : Hint V := .split 0 []

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_239_1006 : hintedCheck 239 1006 false hint_239_1006 = true := by decide +kernel


def hint_239_1007 : Hint V := .leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_239_1007 : hintedCheck 239 1007 false hint_239_1007 = true := by decide +kernel


def hint_239_1013 : Hint V := .split 2 []

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_239_1013 : hintedCheck 239 1013 false hint_239_1013 = true := by decide +kernel


def hint_239_1014 : Hint V := .split 0 []

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_239_1014 : hintedCheck 239 1014 false hint_239_1014 = true := by decide +kernel


def hint_239_1015 : Hint V := .leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_239_1015 : hintedCheck 239 1015 false hint_239_1015 = true := by decide +kernel


def hint_239_1016 : Hint V := .split 0 [(3, .split 1 [(11, .split 2 [])]), (1, .split 2 [(7, .split 1 [])]), (2, .split 1 [(11, .split 2 [])])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_239_1016 : hintedCheck 239 1016 false hint_239_1016 = true := by decide +kernel


def hint_239_1017 : Hint V := .split 0 []

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_239_1017 : hintedCheck 239 1017 false hint_239_1017 = true := by decide +kernel


def hint_239_1018 : Hint V := .split 0 []

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_239_1018 : hintedCheck 239 1018 false hint_239_1018 = true := by decide +kernel


def hint_239_1019 : Hint V := .leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_239_1019 : hintedCheck 239 1019 false hint_239_1019 = true := by decide +kernel


def hint_239_1020 : Hint V := .split 0 [(6, .split 12 []), (9, .split 12 []), (12, .split 5 [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_239_1020 : hintedCheck 239 1020 true hint_239_1020 = true := by decide +kernel


def hint_239_1021 : Hint V := .split 0 []

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_239_1021 : hintedCheck 239 1021 false hint_239_1021 = true := by decide +kernel


def hint_239_1022 : Hint V := .split 0 []

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_239_1022 : hintedCheck 239 1022 false hint_239_1022 = true := by decide +kernel


def hint_239_1023 : Hint V := .leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_239_1023 : hintedCheck 239 1023 false hint_239_1023 = true := by decide +kernel

end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
