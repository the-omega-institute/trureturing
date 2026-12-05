/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd63And960.check_63_960; premises=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.initialRows_eq,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.choices_eq,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.count_eq,D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCaseCore.root_choices
   digest: Checked rows, legal root destinations and split law for residual case (63,960). -/
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.HardCase
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
open private restrict from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
open private rows countBetween from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate

def initialRows : Rows V := [[[(7, 1), (11, 1), (13, 1)], [(7, 2), (11, 2), (14, 2)], [(7, 3), (11, 3), (15, 3)], [(7, 4), (13, 4), (14, 4)], [(7, 5), (13, 5), (15, 5)], [(7, 6), (14, 6), (15, 6)], [(11, 8), (13, 8), (14, 8)], [(11, 9), (13, 9), (15, 9)], [(11, 10), (14, 10), (15, 10)], [(13, 12), (14, 12), (15, 12)]], [[(0, 1)], [(0, 2)], [(0, 3)], [(0, 4)], [(0, 5)], [(0, 6)], [], [], [], []], [[(3, 1), (5, 1), (7, 1)], [(3, 2), (6, 2), (7, 2)], [(5, 4), (6, 4), (7, 4)], [(3, 9), (5, 9), (15, 9)], [(3, 10), (6, 10), (15, 10)], [(3, 11), (7, 11), (15, 11)], [(5, 12), (6, 12), (15, 12)], [(5, 13), (7, 13), (15, 13)], [(6, 14), (7, 14), (15, 14)]], [[(2, 1), (4, 1), (7, 1)], [(2, 3), (6, 3), (7, 3)], [(4, 5), (6, 5), (7, 5)], [(2, 8), (4, 8), (14, 8)], [(2, 10), (6, 10), (14, 10)], [(2, 11), (7, 11), (14, 11)], [(4, 12), (6, 12), (14, 12)], [(4, 13), (7, 13), (14, 13)], [(6, 15), (7, 15), (14, 15)]], [[(1, 2), (4, 2), (7, 2)], [(1, 3), (5, 3), (7, 3)], [(4, 6), (5, 6), (7, 6)], [(1, 8), (4, 8), (13, 8)], [(1, 9), (5, 9), (13, 9)], [(1, 11), (7, 11), (13, 11)], [(4, 12), (5, 12), (13, 12)], [(4, 14), (7, 14), (13, 14)], [(5, 15), (7, 15), (13, 15)]], [[(0, 1), (4, 1), (5, 1)], [(0, 2), (4, 2), (6, 2)], [(0, 3), (5, 3), (6, 3)], [(4, 7), (5, 7), (6, 7)], [(0, 8), (4, 8)], [(0, 9), (5, 9)], [(0, 10), (6, 10)], [(4, 13), (5, 13)], [(4, 14), (6, 14)], [(5, 15), (6, 15)]], [[(1, 4), (2, 4), (7, 4)], [(1, 5), (3, 5), (7, 5)], [(2, 6), (3, 6), (7, 6)], [(1, 8), (2, 8), (11, 8)], [(1, 9), (3, 9), (11, 9)], [(2, 10), (3, 10), (11, 10)], [(1, 13), (7, 13), (11, 13)], [(2, 14), (7, 14), (11, 14)], [(3, 15), (7, 15), (11, 15)]], [[(0, 1), (2, 1), (3, 1)], [(0, 4), (2, 4), (6, 4)], [(0, 5), (3, 5), (6, 5)], [(2, 7), (3, 7), (6, 7)], [(0, 8), (2, 8)], [(0, 9), (3, 9)], [(2, 11), (3, 11)], [(0, 12), (6, 12)], [(2, 14), (6, 14)], [(3, 15), (6, 15)]], [[(0, 2), (1, 2), (3, 2)], [(0, 4), (1, 4), (5, 4)], [(0, 6), (3, 6), (5, 6)], [(1, 7), (3, 7), (5, 7)], [(0, 8), (1, 8)], [(0, 10), (3, 10)], [(1, 11), (3, 11)], [(0, 12), (5, 12)], [(1, 13), (5, 13)], [(3, 15), (5, 15)]], [[(0, 3), (1, 3), (2, 3)], [(0, 5), (1, 5), (4, 5)], [(0, 6), (2, 6), (4, 6)], [(1, 7), (2, 7), (4, 7)], [(0, 9), (1, 9)], [(0, 10), (2, 10)], [(1, 11), (2, 11)], [(0, 12), (4, 12)], [(1, 13), (4, 13)], [(2, 14), (4, 14)]]]

def choices (x : V) : List V := (![
  [1, 2, 3, 4, 5, 6, 8, 9, 10, 12], [2, 3, 4, 5, 7, 8, 9, 11, 13], [1, 3, 4, 6, 7, 8, 10, 11, 14], [1, 2, 5, 6, 7, 9, 10, 11, 15], [1, 2, 5, 6, 7, 8, 12, 13, 14], [1, 3, 4, 6, 7, 9, 12, 13, 15], [2, 3, 4, 5, 7, 10, 12, 14, 15], [1, 2, 3, 4, 5, 6, 11, 13, 14, 15], [0], [0], [0], [1, 2, 3, 7, 8, 9, 10, 13, 14, 15], [0], [1, 4, 5, 7, 8, 9, 11, 12, 14, 15], [2, 4, 6, 7, 8, 10, 11, 12, 13, 15], [3, 5, 6, 7, 9, 10, 11, 12, 13, 14]] : V → List V) x

theorem initialRows_eq : rows 63 960 = initialRows := by decide +kernel

theorem choices_eq : admissibleChoice 960 = choices := by
  funext x
  fin_cases x <;> decide +kernel

theorem count_eq : countBetween 63 960 = 12 := by decide +kernel

theorem split_sound (budget : Nat) (choices : V → List V) (fuel : Nat)
    (rows : Rows V) (y : V) (children : List (V × Hint V))
    (h : ∀ z ∈ choices y, replay budget choices fuel (restrict rows y z)
        ((children.lookup z).getD .leaf) = true) :
    replay budget choices (fuel+1) rows (.split y children) = true := by
  simpa only [replay, List.all_eq_true] using h

theorem root_choices : choices 3 = [1, 2, 5, 6, 7, 9, 10, 11, 15] := by decide +kernel

end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.HardCase
