/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest223
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest223
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Proposed best-response replay trees for specified dense normal selection masks. -/
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
open private Mask OrbitCover Certificate dense rows representatives swapMask normal key selected eligible countBetween countBetween_swap from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate
open Finset
open scoped BigOperators


def hint_223_510 : Hint V := .split 1 []


def hint_223_830 : Hint V := .split 0 [(9, .split 1 []), (1, .split 1 [(11, .split 9 []), (13, .split 9 [])]), (8, .split 1 [])]


def hint_223_878 : Hint V := .split 0 [(3, .split 1 [(13, .split 5 [])]), (5, .split 1 [(13, .split 5 [])]), (9, .split 1 [(13, .split 5 [])]), (1, .split 1 [(13, .split 5 [])])]


def hint_223_886 : Hint V := .split 0 [(5, .split 1 [(13, .split 9 [])]), (1, .split 1 [(13, .split 9 [])]), (8, .split 1 [(13, .split 9 [])])]


def hint_223_894 : Hint V := .split 0 [(6, .split 10 []), (10, .split 6 []), (12, .split 6 [])]


def hint_223_895 : Hint V := .leaf


def hint_223_1022 : Hint V := .split 1 []


def hint_223_1023 : Hint V := .leaf

end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
