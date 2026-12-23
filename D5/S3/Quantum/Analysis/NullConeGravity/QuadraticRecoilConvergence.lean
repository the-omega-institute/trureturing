/- GID: D5/S3/Quantum/Analysis/NullConeGravity/QuadraticRecoilConvergence
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/QuadraticRecoilConvergence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The quadratic recoil of the bilateral shift converges strongly with maximal defects along an explicit small-angle sequence. -/

import D5.S3.Observer.Approximation.ReadoutUpdateCommutatorFactorization
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.QuadraticRecoilConvergence

open D5.S3.Observer.Approximation.ReadoutUpdateCommutatorFactorization
open Filter
open scoped ENNReal lp Topology

noncomputable section

abbrev Ladder := ObserverHilbertSpace ℤ

private def diagonalPhase (θ : ℝ) (n : ℤ) : ℂ :=
  Complex.exp ((↑(θ * (n : ℝ)^2) : ℂ) * Complex.I)

private def stepDefect (θ : ℝ) (n : ℤ) : ℂ :=
  Complex.exp ((↑(θ * (2 * (n : ℝ) + 1)) : ℂ) * Complex.I) - 1

private lemma norm_stepDefect_le (θ : ℝ) (n : ℤ) : ‖stepDefect θ n‖ ≤ 2 := by
  unfold stepDefect
  calc
    _ ≤ ‖Complex.exp ((↑(θ * (2 * (n : ℝ) + 1)) : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ :=
      norm_sub_le _ _
    _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num

private def diagonalCoefficients (θ : ℝ) : lp (fun _ : ℤ => ℂ) ∞ :=
  ⟨diagonalPhase θ, memℓp_infty_iff.mpr ⟨1, by
    rintro _ ⟨n, rfl⟩
    change ‖Complex.exp ((↑(θ * (n : ℝ)^2) : ℂ) * Complex.I)‖ ≤ 1
    rw [Complex.norm_exp_ofReal_mul_I]⟩⟩

private def stepCoefficients (θ : ℝ) : lp (fun _ : ℤ => ℂ) ∞ :=
  ⟨stepDefect θ, memℓp_infty_iff.mpr ⟨2, by
    rintro _ ⟨n, rfl⟩
    exact norm_stepDefect_le θ n⟩⟩

/-- The quadratic phase acts diagonally on integer momentum. -/
def quadraticUnitary (θ : ℝ) : Ladder →L[ℂ] Ladder :=
  diagonalOperator (diagonalCoefficients θ)

/-- The bilateral shift sends one input momentum to the next integer. -/
def shift : Ladder ≃ₗᵢ[ℂ] Ladder :=
  updateLinearIsometryEquiv (Equiv.addRight 1)

/-- The difference between the recoiling shift and the bare shift. -/
def recoilDefect (θ : ℝ) : Ladder →L[ℂ] Ladder :=
  ((shift : Ladder →L[ℂ] Ladder).comp (diagonalOperator (stepCoefficients θ)))

private lemma phase_product (θ : ℝ) (n : ℤ) :
    diagonalPhase θ (n + 1) * diagonalPhase (-θ) n - 1 = stepDefect θ n := by
  unfold diagonalPhase stepDefect
  rw [← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Without recoil the defect vanishes. -/
private theorem recoilDefect_zero : recoilDefect 0 = 0 := by
  ext ψ i
  change stepDefect 0 (i - 1) * ψ (i - 1) = 0
  simp [stepDefect]

/-- The coefficient readout represents the actual conjugation difference. -/
private theorem recoilDefect_eq_conjugation (θ : ℝ) :
    recoilDefect θ =
      (quadraticUnitary θ).comp
        ((shift : Ladder →L[ℂ] Ladder).comp (quadraticUnitary (-θ))) -
        (shift : Ladder →L[ℂ] Ladder) := by
  ext ψ i
  change (diagonalOperator (stepCoefficients θ) ψ) (i - 1) =
    (quadraticUnitary θ (shift (quadraticUnitary (-θ) ψ))) i - ψ (i - 1)
  simp only [quadraticUnitary, diagonalOperator_apply]
  change stepDefect θ (i - 1) * ψ (i - 1) =
    diagonalPhase θ i * (diagonalPhase (-θ) (i - 1) * ψ (i - 1)) - ψ (i - 1)
  have h := phase_product θ (i - 1)
  rw [sub_add_cancel] at h
  rw [← h]
  ring

private lemma diagonal_strong (ψ : Ladder) :
    Tendsto (fun θ : ℝ => diagonalOperator (stepCoefficients θ) ψ) (𝓝 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsum : Summable (fun n : ℤ => 4 * ‖ψ n‖ ^ 2) := by
    have hψ := (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp ψ.2
    simpa using hψ.mul_left (4 : ℝ)
  have hpoint (n : ℤ) :
      Tendsto (fun θ : ℝ => ‖stepDefect θ n * ψ n‖ ^ 2) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun θ : ℝ => ‖stepDefect θ n * ψ n‖ ^ 2) := by
      unfold stepDefect
      fun_prop
    have hz : ‖stepDefect 0 n * ψ n‖ ^ 2 = 0 := by simp [stepDefect]
    have hv : Tendsto (fun θ : ℝ => ‖stepDefect θ n * ψ n‖ ^ 2) (𝓝 0)
        (𝓝 (‖stepDefect 0 n * ψ n‖ ^ 2)) := hcont.continuousAt
    rwa [hz] at hv
  have hbound (θ : ℝ) (n : ℤ) :
      ‖‖stepDefect θ n * ψ n‖ ^ 2‖ ≤ 4 * ‖ψ n‖ ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    gcongr
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_stepDefect_le θ n) 2).trans_eq (by norm_num)
  have hseries : Tendsto (fun θ : ℝ => ∑' n : ℤ, ‖stepDefect θ n * ψ n‖ ^ 2)
      (𝓝 0) (𝓝 0) := by
    simpa only [tsum_zero] using
      (tendsto_tsum_of_dominated_convergence hsum hpoint (Eventually.of_forall hbound))
  have hnorm (θ : ℝ) :
      ‖diagonalOperator (stepCoefficients θ) ψ‖ ^ 2 =
        ∑' n : ℤ, ‖stepDefect θ n * ψ n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal)
      (diagonalOperator (stepCoefficients θ) ψ)
    simpa [stepCoefficients, Real.rpow_two] using h
  have hsq : Tendsto (fun θ : ℝ => ‖diagonalOperator (stepCoefficients θ) ψ‖ ^ 2)
      (𝓝 0) (𝓝 0) := hseries.congr fun θ => (hnorm θ).symm
  have hs := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hsq
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hs

/-- At each fixed input vector, the defect tends to zero in the Hilbert norm. -/
private theorem recoilDefect_strong (ψ : Ladder) :
    Tendsto (fun θ : ℝ => recoilDefect θ ψ) (𝓝 0) (𝓝 0) := by
  have h := shift.continuous.continuousAt.tendsto.comp (diagonal_strong ψ)
  simpa [recoilDefect, Function.comp_def] using h

private def badAngle (j : ℕ) : ℝ := Real.pi / (2 * (j : ℝ) + 1)

private lemma badAngle_tendsto : Tendsto badAngle atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => 2 * (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => by linarith [Nat.cast_nonneg (α := ℝ) j])
      tendsto_natCast_atTop_atTop
  exact h.const_div_atTop Real.pi

private lemma at_badAngle (j : ℕ) : ‖stepDefect (badAngle j) (j : ℤ)‖ = 2 := by
  unfold stepDefect badAngle
  have hpos : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
  rw [Int.cast_natCast, div_mul_cancel₀ _ hpos.ne', Complex.exp_pi_mul_I]
  norm_num

/-- The actual quadratic conjugation converges strongly and has maximal norm defect
along an explicit sequence of positive angles tending to zero. -/
theorem recoil_topology :
    let defect : ℝ → Ladder →L[ℂ] Ladder := recoilDefect
    defect 0 = 0 ∧
    (∀ θ, defect θ =
      (quadraticUnitary θ).comp
        ((shift : Ladder →L[ℂ] Ladder).comp (quadraticUnitary (-θ))) -
        (shift : Ladder →L[ℂ] Ladder)) ∧
    (∀ ψ : Ladder, Tendsto (fun θ : ℝ => defect θ ψ) (𝓝 0) (𝓝 0)) ∧
    ∃ angles : ℕ → ℝ, Tendsto angles atTop (𝓝 0) ∧
      (∀ j, 0 < angles j ∧ ‖defect (angles j)‖ = 2) := by
  dsimp only
  refine ⟨recoilDefect_zero, recoilDefect_eq_conjugation, recoilDefect_strong,
    badAngle, badAngle_tendsto, fun j => ⟨by unfold badAngle; positivity, ?_⟩⟩
  unfold recoilDefect
  rw [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp, diagonalOperator_norm]
  apply le_antisymm
  · exact lp.norm_le_of_forall_le (by norm_num) (norm_stepDefect_le _)
  · have h := lp.norm_apply_le_norm (p := (∞ : ENNReal)) (by simp)
      (stepCoefficients (badAngle j)) (j : ℤ)
    exact (at_badAngle j).symm.le.trans h

end

end D5.S3.Quantum.Analysis.NullConeGravity.QuadraticRecoilConvergence
