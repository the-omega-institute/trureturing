/- GID: D5/S3/Quantum/Measurement/UniformCertification/CompactGap
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/UniformCertification/CompactGap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A positive separation of two-basis outcome laws on low-fidelity pure states. -/

import D5.S3.Quantum.Measurement.UniformCertification.PureContinuity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Measurement.UniformCertification

open Matrix BigOperators
open scoped Matrix

noncomputable section

/-- Both labelled outcome laws, indexed by a choice of the two settings and a bitstring. -/
def summary {n : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ) (v : Bits n → ℂ) : Fin 2 × Bits n → ℝ :=
  fun i => born (if i.1 = 0 then 1 else U) (pureMatrix v) i.2

private lemma continuous_mass {B : Type*} [Fintype B] :
    Continuous (mass : (B → ℂ) → ℝ) := by
  unfold mass
  exact continuous_finsetSum _ fun i _ =>
    Complex.continuous_normSq.comp (continuous_apply i)

private lemma continuous_summary {n : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Continuous (summary (n := n) U) := by
  apply continuous_pi
  intro i
  simp only [summary, born_pure, Matrix.mulVec, dotProduct]
  apply Complex.continuous_normSq.comp
  fun_prop

private lemma continuous_fidelity {n : ℕ} (target : Bits n → ℂ) :
    Continuous (fun v : Bits n → ℂ => fidelity target (pureMatrix v)) := by
  unfold fidelity
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureMatrix, Matrix.vecMulVec_apply,
    Pi.star_apply]
  fun_prop

private lemma unit_ball {n : ℕ} (v : Bits n → ℂ) (hv : mass v = 1) : ‖v‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg (ι := Bits n) (G := fun _ => ℂ) (x := v) (by norm_num : (0 : ℝ) ≤ 1)).2 ?_
  intro b
  have hb : Complex.normSq (v b) ≤ mass v :=
    Finset.single_le_sum (fun c _ => Complex.normSq_nonneg (v c)) (Finset.mem_univ b)
  rw [hv, Complex.normSq_eq_norm_sq] at hb
  nlinarith [norm_nonneg (v b)]

/-- For every strictly subunit fidelity cutoff there is a strictly positive gap in the
two-setting data whenever those data identify the target among normalized pure states. -/
theorem compact_gap {n : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ)
    (target : Bits n → ℂ) (ht : mass target = 1)
    (hunique : ∀ v : Bits n → ℂ, mass v = 1 → summary U v = summary U target →
      pureMatrix v = pureMatrix target) (β : ℝ) (hβ : 0 < β) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Bits n → ℂ, mass v = 1 →
      fidelity target (pureMatrix v) ≤ 1 - β → δ ≤ ‖summary U v - summary U target‖ := by
  let K : Set (Bits n → ℂ) :=
    {v | mass v = 1} ∩ {v | fidelity target (pureMatrix v) ≤ 1 - β}
  have hclosed : IsClosed K :=
    (isClosed_eq continuous_mass continuous_const).inter
      (isClosed_le (continuous_fidelity target) continuous_const)
  have hcompact : IsCompact K := (isCompact_closedBall (0 : Bits n → ℂ) 1).of_isClosed_subset
    hclosed (by
      intro v hv
      simpa [Metric.mem_closedBall, dist_zero_right] using unit_ball v hv.1)
  let f (v : Bits n → ℂ) := ‖summary U v - summary U target‖
  have hcont : Continuous f := ((continuous_summary U).sub continuous_const).norm
  by_cases hK : K.Nonempty
  · obtain ⟨v, hv, hmin⟩ := hcompact.exists_isMinOn hK hcont.continuousOn
    refine ⟨f v, ?_, fun w hw hwf => hmin ⟨hw, hwf⟩⟩
    by_contra h
    have hzero : f v = 0 := le_antisymm (le_of_not_gt h) (norm_nonneg _)
    have he : summary U v = summary U target := sub_eq_zero.mp (norm_eq_zero.mp hzero)
    have hp := hunique v hv.1 he
    have hvf := hv.2
    change fidelity target (pureMatrix v) ≤ 1 - β at hvf
    rw [hp, pure_fidelity, ← mass_eq_normSq, ht] at hvf
    norm_num at hvf
    linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro v hv hf
    exact (hK ⟨v, hv, hf⟩).elim

end
end D5.S3.Quantum.Measurement.UniformCertification
