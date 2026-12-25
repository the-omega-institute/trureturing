/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Separation
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Separation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At (5,2) the classical optimum is 9/20 and a rational dimension-ten quantum strategy strictly exceeds 469735133247/10^12. -/
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Result
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Quantum

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Separation
open D5.S3.Quantum.Entanglement
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.HypercubeRendezvousClassicalOptimum (classicalValues IsClassical Strategy winCount)
open _root_.D5.S3.Quantum.Entanglement.HypercubeRendezvousQuantumGap (QValues value omegaQ)
open private quantum_bound from D5.S3.Quantum.Entanglement.HypercubeRendezvousQuantumGap

theorem result :
    (∀ f g : Strategy, winCount f g ≤ 72) ∧
    (∃ f g : Strategy, winCount f g = 72) ∧
    IsGreatest classicalValues (9 / 20 : ℝ) ∧
    (469735133247 / 10^12 : ℝ) < value RendezvousFiveTwo.strategy.prob ∧
    value RendezvousFiveTwo.strategy.prob ≤ omegaQ 5 2 ∧
    (9 / 20 : ℝ) < omegaQ 5 2 ∧
    (∀ P : _root_.D5.S3.Quantum.Entanglement.HypercubeRendezvousQuantumGap.Correlation 5 2, IsClassical P → value P < value RendezvousFiveTwo.strategy.prob) ∧
    (∀ x a, (RendezvousFiveTwo.strategy.E x a).rank = 1 ∧
      RendezvousFiveTwo.strategy.E x a * RendezvousFiveTwo.strategy.E x a = RendezvousFiveTwo.strategy.E x a) ∧
    (∀ y b, (RendezvousFiveTwo.strategy.F y b).rank = 1 ∧
      RendezvousFiveTwo.strategy.F y b * RendezvousFiveTwo.strategy.F y b = RendezvousFiveTwo.strategy.F y b) := by
  have hclass := _root_.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Result.result
  have hquantum := RendezvousFiveTwo.result
  have hstrict : (9 / 20 : ℝ) < value RendezvousFiveTwo.strategy.prob :=
    (by norm_num : (9 / 20 : ℝ) < (469735133247 / 10^12 : ℝ)).trans hquantum
  have hsup : value RendezvousFiveTwo.strategy.prob ≤ omegaQ 5 2 := by
    apply le_csSup
    · refine ⟨((Nat.choose (2 * 2) 2 : ℝ) / RendezvousVectorSystemGap.n 5 2) *
        (1 - RendezvousVectorSystemGap.kappa 5 2), ?_⟩
      rintro v ⟨P, ⟨α, β, fα, fβ, dα, dβ, S, hS⟩, hr⟩
      subst P
      subst v
      exact quantum_bound S (by decide) (by decide)
    · exact ⟨RendezvousFiveTwo.strategy.prob,
        ⟨Fin 10, Fin 10, inferInstance, inferInstance, inferInstance, inferInstance,
          RendezvousFiveTwo.strategy, rfl⟩, rfl⟩
  refine ⟨_root_.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Result.deterministic_upper,
    _root_.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.HypercubeRendezvousClassicalOptimum.witness_attains,
    hclass, hquantum, hsup, hstrict.trans_le hsup, ?_, RendezvousFiveTwo.rank_one_projectors⟩
  intro P hP
  exact (hclass.2 ⟨P, hP, rfl⟩).trans_lt hstrict



end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Separation
