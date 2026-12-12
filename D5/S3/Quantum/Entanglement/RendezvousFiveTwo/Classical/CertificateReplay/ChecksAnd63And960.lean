/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd63And960
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd63And960
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Proposed best-response replay trees for specified dense normal selection masks. -/
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.HardCase1
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.HardCase2
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.HardCase5
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.HardCase6
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.HardCase7
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.HardCase9
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.HardCase10
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.HardCase11
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.HardCase15

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.HardCase D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
open private restrict from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch

def hint_63_960 : Hint V := .split 3 [(1, branchHint_1), (2, branchHint_2), (5, branchHint_5), (6, branchHint_6), (7, branchHint_7), (9, branchHint_9), (10, branchHint_10), (11, branchHint_11), (15, branchHint_15)]

end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
