/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest127
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest127
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Result.fiberBound; premises=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest127.check_127_981,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest127.check_127_982,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest127.check_127_983,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest127.check_127_990,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest127.check_127_991,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest127.check_127_1013,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest127.check_127_1015,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest127.check_127_1023
   digest: Checked best-response replay bounds for specified dense normal selection masks. -/
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
open private Mask OrbitCover Certificate dense rows representatives swapMask normal key selected eligible countBetween countBetween_swap from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate
open Finset
open scoped BigOperators


def hint_127_981 : Hint V := .split 0 [(9, .split 9 [(15, .split 10 [])]), (10, .split 9 [(15, .split 10 [])]), (12, .split 9 [(15, .split 10 [])]), (8, .split 9 [(15, .split 10 [])])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_127_981 : hintedCheck 127 981 true hint_127_981 = true := by decide +kernel


def hint_127_982 : Hint V := .split 0 [(5, .split 1 [(13, .split 4 [])]), (2, .split 1 [(13, .split 4 [])]), (4, .split 1 [(13, .split 4 [])])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_127_982 : hintedCheck 127 982 false hint_127_982 = true := by decide +kernel


def hint_127_983 : Hint V := .split 0 []

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_127_983 : hintedCheck 127 983 false hint_127_983 = true := by decide +kernel


def hint_127_990 : Hint V := .split 1 []

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_127_990 : hintedCheck 127 990 false hint_127_990 = true := by decide +kernel


def hint_127_991 : Hint V := .leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_127_991 : hintedCheck 127 991 false hint_127_991 = true := by decide +kernel


def hint_127_1013 : Hint V := .split 0 [(9, .split 10 []), (10, .split 9 []), (12, .split 9 []), (8, .split 9 [])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_127_1013 : hintedCheck 127 1013 true hint_127_1013 = true := by decide +kernel


def hint_127_1015 : Hint V := .leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_127_1015 : hintedCheck 127 1015 true hint_127_1015 = true := by decide +kernel


def hint_127_1023 : Hint V := .leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem check_127_1023 : hintedCheck 127 1023 false hint_127_1023 = true := by decide +kernel

end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
