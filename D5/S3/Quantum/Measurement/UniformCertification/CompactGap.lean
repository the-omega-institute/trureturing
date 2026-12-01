/- GID: D5/S3/Quantum/Measurement/UniformCertification/CompactGap
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/UniformCertification/CompactGap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A positive separation of two-basis outcome laws on low-fidelity pure states. -/

import D5.S3.Quantum.Measurement.UniformCertification.ExactIdentification
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Measurement.UniformCertification

open Matrix BigOperators
open scoped Matrix

noncomputable section

/-- The sum of squared moduli of a finite amplitude. -/
def mass {B : Type*} [Fintype B] (v : B → ℂ) : ℝ := ∑ b, Complex.normSq (v b)

lemma mass_eq_normSq {B : Type*} [Fintype B] (v : B → ℂ) :
    (mass v : ℂ) = star v ⬝ᵥ v := by
  simp [mass, dotProduct, Complex.normSq_eq_conj_mul_self, Pi.star_apply]

lemma target_mass : mass target = 1 := by
  have h := six_qubit_exact.1
  rw [← mass_eq_normSq] at h
  exact_mod_cast h

/-- Both labelled outcome laws, indexed by a choice of the two settings and a bitstring. -/
def summary (v : Bits 6 → ℂ) : Fin 2 × Bits 6 → ℝ :=
  fun i => born (if i.1 = 0 then 1 else hadamard) (pureMatrix v) i.2

private lemma continuous_mass {B : Type*} [Fintype B] :
    Continuous (mass : (B → ℂ) → ℝ) := by
  unfold mass
  exact continuous_finsetSum _ fun i _ =>
    Complex.continuous_normSq.comp (continuous_apply i)

private lemma continuous_summary : Continuous summary := by
  apply continuous_pi
  intro i
  simp only [summary, born_pure, Matrix.mulVec, dotProduct]
  apply Complex.continuous_normSq.comp
  fun_prop

private lemma continuous_fidelity :
    Continuous (fun v : Bits 6 → ℂ => fidelity target (pureMatrix v)) := by
  unfold fidelity
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureMatrix, Matrix.vecMulVec_apply,
    Pi.star_apply]
  fun_prop

private lemma self_fidelity : fidelity target (pureMatrix target) = 1 := by
  unfold fidelity
  rw [Matrix.mul_vecMulVec, trace_vecMulVec, Matrix.vecMulVec_mulVec]
  have h := six_qubit_exact.1
  rw [h]
  simp only [MulOpposite.op_one, one_smul, dotProduct_comm target, h]
  norm_num

private lemma summary_unique (v : Bits 6 → ℂ) (h : summary v = summary target) :
    pureMatrix v = pureMatrix target := by
  apply two_basis_unique
  · intro b
    simpa [summary] using congrFun h (0, b)
  · intro b
    simpa [summary] using congrFun h (1, b)

private lemma unit_ball (v : Bits 6 → ℂ) (hv : mass v = 1) : ‖v‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg (ι := Bits 6) (G := fun _ => ℂ) (x := v) (by norm_num : (0 : ℝ) ≤ 1)).2 ?_
  intro b
  have hb : Complex.normSq (v b) ≤ mass v :=
    Finset.single_le_sum (fun c _ => Complex.normSq_nonneg (v c)) (Finset.mem_univ b)
  rw [hv, Complex.normSq_eq_norm_sq] at hb
  nlinarith [norm_nonneg (v b)]

/-- For every strictly subunit fidelity cutoff there is a strictly positive gap in the
two-setting data, uniformly on the whole complex pure-state sphere. -/
theorem compact_gap (β : ℝ) (hβ : 0 < β) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Bits 6 → ℂ, mass v = 1 →
      fidelity target (pureMatrix v) ≤ 1 - β → δ ≤ ‖summary v - summary target‖ := by
  let K : Set (Bits 6 → ℂ) :=
    {v | mass v = 1} ∩ {v | fidelity target (pureMatrix v) ≤ 1 - β}
  have hclosed : IsClosed K :=
    (isClosed_eq continuous_mass continuous_const).inter
      (isClosed_le continuous_fidelity continuous_const)
  have hcompact : IsCompact K := (isCompact_closedBall (0 : Bits 6 → ℂ) 1).of_isClosed_subset
    hclosed (by
      intro v hv
      simpa [Metric.mem_closedBall, dist_zero_right] using unit_ball v hv.1)
  let f (v : Bits 6 → ℂ) := ‖summary v - summary target‖
  have hcont : Continuous f := (continuous_summary.sub continuous_const).norm
  by_cases hK : K.Nonempty
  · obtain ⟨v, hv, hmin⟩ := hcompact.exists_isMinOn hK hcont.continuousOn
    refine ⟨f v, ?_, fun w hw hwf => hmin ⟨hw, hwf⟩⟩
    by_contra h
    have hzero : f v = 0 := le_antisymm (le_of_not_gt h) (norm_nonneg _)
    have he : summary v = summary target := sub_eq_zero.mp (norm_eq_zero.mp hzero)
    have hp := summary_unique v he
    have hvf := hv.2
    change fidelity target (pureMatrix v) ≤ 1 - β at hvf
    rw [hp, self_fidelity] at hvf
    linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro v hv hf
    exact (hK ⟨v, hv, hf⟩).elim

end
end D5.S3.Quantum.Measurement.UniformCertification
