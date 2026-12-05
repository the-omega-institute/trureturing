/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd63And961
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd63And961
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Result.fiberBound; premises=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd63And961.check_63_961
   digest: Checked best-response replay bounds for specified dense normal selection masks. -/
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Case63961.Branch1
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Case63961.Branch2
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Case63961.Branch5
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Case63961.Branch6
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Case63961.Branch7
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Case63961.Branch9
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Case63961.Branch10
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Case63961.Branch11
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Case63961.Branch15

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Case63961
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
open private restrict from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch

def hint_63_961 : Hint V := .split 3 [(1, branchHint_1), (2, branchHint_2), (5, branchHint_5), (6, branchHint_6), (7, branchHint_7), (9, branchHint_9), (10, branchHint_10), (11, branchHint_11), (15, branchHint_15)]

set_option maxHeartbeats 2000000 in
theorem check_63_961 : hintedCheck 63 961 false hint_63_961 = true := by
  unfold hintedCheck
  rw [count_eq, initialRows_eq, choices_eq]
  dsimp only
  rw [show (36 : Nat) - 13 = 23 by decide, show decide (13 ≤ (36 : Nat)) = true by decide, Bool.true_and]
  simp only [Bool.false_eq_true, ite_false]
  unfold hint_63_961
  apply D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.HardCase.split_sound
  intro z hz
  rw [root_choices] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch_1
  · exact branch_2
  · exact branch_5
  · exact branch_6
  · exact branch_7
  · exact branch_9
  · exact branch_10
  · exact branch_11
  · exact branch_15

end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks
