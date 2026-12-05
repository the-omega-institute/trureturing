/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Branch6
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Branch6
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd63And961.check_63_961; premises=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Branch6.branchRows_eq_6,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Branch6.branch_6
   digest: Exact restricted replay for residual case (63,961) with Bob destination 6. -/
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Case63961.Core

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Case63961
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
open private restrict from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
open private rows countBetween from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate

def branchRows_6 : Rows V := [[[(7, 1), (11, 1), (13, 1)], [(7, 2), (11, 2), (14, 2)], [(7, 3), (11, 3), (15, 3)], [(7, 4), (13, 4), (14, 4)], [(7, 5), (13, 5), (15, 5)], [(7, 6), (14, 6), (15, 6)], [(11, 8), (13, 8), (14, 8)], [(11, 9), (13, 9), (15, 9)], [(11, 10), (14, 10), (15, 10)], [(13, 12), (14, 12), (15, 12)]], [[(0, 1)], [(0, 2)], [(0, 3)], [(0, 4)], [(0, 5)], [(0, 6)], [], [], [], []], [[(5, 1), (7, 1)], [(6, 2), (7, 2)], [(5, 4), (6, 4), (7, 4)], [(5, 9), (15, 9)], [(6, 10), (15, 10)], [(7, 11), (15, 11)], [(5, 12), (6, 12), (15, 12)], [(5, 13), (7, 13), (15, 13)], [(6, 14), (7, 14), (15, 14)]], [[(2, 1), (4, 1), (7, 1)], [(2, 3), (6, 3), (7, 3)], [(4, 5), (6, 5), (7, 5)], [(2, 8), (4, 8), (14, 8)], [(2, 10), (6, 10), (14, 10)], [(2, 11), (7, 11), (14, 11)], [(4, 12), (6, 12), (14, 12)], [(4, 13), (7, 13), (14, 13)], [(6, 15), (7, 15), (14, 15)]], [[(4, 2), (7, 2)], [(5, 3), (7, 3)], [(4, 6), (5, 6), (7, 6)], [(4, 8), (13, 8)], [(5, 9), (13, 9)], [(7, 11), (13, 11)], [(4, 12), (5, 12), (13, 12)], [(4, 14), (7, 14), (13, 14)], [(5, 15), (7, 15), (13, 15)]], [[(0, 1), (4, 1), (5, 1)], [(0, 2), (4, 2), (6, 2)], [(0, 3), (5, 3), (6, 3)], [(4, 7), (5, 7), (6, 7)], [(0, 8), (4, 8)], [(0, 9), (5, 9)], [(0, 10), (6, 10)], [(4, 13), (5, 13)], [(4, 14), (6, 14)], [(5, 15), (6, 15)]], [[(2, 4), (7, 4)], [(7, 5)], [(2, 6), (3, 6), (7, 6)], [(2, 8), (11, 8)], [(11, 9)], [(2, 10), (11, 10)], [(7, 13), (11, 13)], [(2, 14), (7, 14), (11, 14)], [(7, 15), (11, 15)]], [[(0, 1), (2, 1)], [(0, 4), (2, 4), (6, 4)], [(0, 5), (6, 5)], [(2, 7), (6, 7)], [(0, 8), (2, 8)], [(0, 9)], [(2, 11)], [(0, 12), (6, 12)], [(2, 14), (6, 14)], [(6, 15)]], [[(0, 2)], [(0, 4), (5, 4)], [(0, 6), (3, 6), (5, 6)], [(5, 7)], [(0, 8)], [(0, 10)], [], [(0, 12), (5, 12)], [(5, 13)], [(5, 15)]], [[(0, 3), (2, 3)], [(0, 5), (4, 5)], [(0, 6), (2, 6), (4, 6)], [(2, 7), (4, 7)], [(0, 9)], [(0, 10), (2, 10)], [(2, 11)], [(0, 12), (4, 12)], [(4, 13)], [(2, 14), (4, 14)]]]

theorem branchRows_eq_6 : restrict initialRows 3 6 = branchRows_6 := by decide +kernel

def branchHint_6 : Hint V := .split 2 [(3, .split 0 [(5, .split 5 []), (6, .split 5 [])]), (6, .split 0 [(3, .split 5 []), (5, .split 5 [(6, .split 6 []), (7, .split 6 [])]), (6, .split 5 [(3, .split 7 []), (6, .split 7 [(6, .split 6 []), (14, .split 6 [])]), (9, .split 7 []), (12, .split 4 []), (15, .split 7 []), (1, .split 7 []), (4, .split 7 []), (7, .split 4 []), (13, .split 7 [])]), (12, .split 5 []), (1, .split 5 []), (2, .split 4 []), (4, .split 6 [(4, .split 5 []), (7, .split 5 [])])]), (10, .split 0 [(5, .split 5 []), (6, .split 5 [])]), (1, .split 0 [(5, .split 5 []), (6, .split 5 [])]), (4, .split 0 [(5, .split 5 []), (6, .split 5 [(6, .split 6 []), (7, .split 6 [])]), (4, .split 5 [])]), (7, .split 0 [(3, .split 5 []), (5, .split 5 []), (6, .split 6 [(7, .split 5 [])]), (1, .split 5 []), (2, .split 5 [(6, .split 6 [])]), (4, .split 5 [])]), (8, .split 0 [(5, .split 5 []), (6, .split 5 [])]), (11, .split 0 [(5, .split 5 []), (6, .split 5 [])]), (14, .split 5 [(3, .split 6 [(14, .split 7 [])]), (6, .split 7 [(6, .split 6 []), (14, .split 6 [(12, .split 0 []), (14, .split 4 [])])]), (9, .split 6 [(14, .split 7 [])]), (12, .split 0 [(6, .split 6 [(14, .split 7 [])]), (2, .split 6 [])]), (15, .split 6 [(14, .split 7 [])]), (1, .split 4 [(14, .split 6 [])]), (4, .split 4 [(14, .split 6 [])]), (7, .split 6 [(14, .split 7 [])]), (13, .split 4 [(14, .split 6 [])])])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem branch_6 : replay 23 choices 15 (restrict initialRows 3 6) branchHint_6 = true := by
  rw [branchRows_eq_6]
  decide +kernel

end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Case63961
