/- GID: D5/S3/Quantum/Analysis/NullConeGravity/RadiationAcousticEntropy
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/RadiationAcousticEntropy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The radiation acoustic entropy has a positive Hessian and a signed fan derivative. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Omega original.

The radiation energy and momentum determine the entropy differential on a
primitive path. The differentiated entropy covector is positive in its
quadratic contraction and has a definite momentum sign on each rarefaction.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.RadiationAcousticEntropy

/-- A curve in rest energy density and Eulerian velocity. -/
structure PrimitivePath where
  density : ℝ → ℝ
  velocity : ℝ → ℝ

/-- Normal acoustic energy. -/
noncomputable def energy (p : PrimitivePath) (x : ℝ) : ℝ :=
  p.density x * ((4 / 3) * (1 - p.velocity x ^ 2)⁻¹ - 1 / 3)

/-- Normal acoustic momentum. -/
noncomputable def momentum (p : PrimitivePath) (x : ℝ) : ℝ :=
  (4 / 3) * p.density x * (1 - p.velocity x ^ 2)⁻¹ * p.velocity x

/-- The mathematical entropy in the acoustic variables, evaluated on the primitive path. -/
noncomputable def entropy (p : PrimitivePath) (x : ℝ) : ℝ :=
  -(p.density x ^ (3 / 4 : ℝ) * (1 - p.velocity x ^ 2) ^ (-1 / 2 : ℝ))

/-- The positive factor in the entropy covector. -/
noncomputable def factor (p : PrimitivePath) (x : ℝ) : ℝ :=
  (3 / 4) * p.density x ^ (-1 / 4 : ℝ) * (1 - p.velocity x ^ 2) ^ (-1 / 2 : ℝ)

/-- Energy component of the entropy covector. -/
noncomputable def dualEnergy (p : PrimitivePath) (x : ℝ) : ℝ := -factor p x

/-- Momentum component of the entropy covector. -/
noncomputable def dualMomentum (p : PrimitivePath) (x : ℝ) : ℝ := factor p x * p.velocity x

/-- Normalized entropy Hessian in log-density and rapidity increments. -/
noncomputable def normalizedHessian (v r u : ℝ) : ℝ := r^2 / 4 + (2/3) * v * r * u + (4/3) * u^2

private theorem hasDerivAt_rpow_relative {f : ℝ → ℝ} {x r : ℝ}
    (hf : 0 < f x) (h : HasDerivAt f (f x * r) x) (s : ℝ) :
    HasDerivAt (fun t => f t ^ s) (f x ^ s * (s * r)) x := by
  convert (Real.hasDerivAt_rpow_const (p := s) (Or.inl hf.ne')).comp x h using 1
  · rfl
  · rw [Real.rpow_sub_one hf.ne']
    field_simp

/-- The entropy differential, positive Hessian and oriented fan derivative for radiation. -/
theorem acoustic_entropy_differential (p : PrimitivePath) :
    let observe := dualMomentum p
    ∀ x r u : ℝ,
      0 < p.density x →
      |p.velocity x| < 1 →
      HasDerivAt p.density (p.density x * r) x →
      HasDerivAt p.velocity ((1 - p.velocity x ^ 2) * u) x →
      let A := factor p x
      let v := p.velocity x
      let E' := deriv (energy p) x
      let J' := deriv (momentum p) x
      HasDerivAt (entropy p) (-A * (E' - v * J')) x ∧
      HasDerivAt (dualEnergy p) (A * (r / 4 - v * u)) x ∧
      HasDerivAt observe (A * (u - v * r / 4)) x ∧
      deriv (dualEnergy p) x * E' + deriv observe x * J' =
        A * p.density x * normalizedHessian v r u ∧
      ((r ≠ 0 ∨ u ≠ 0) → 0 < A * p.density x * normalizedHessian v r u) ∧
      (∀ sign : ℝ, (sign = 1 ∨ sign = -1) → 0 ≤ u →
        r = sign * (4 / Real.sqrt 3) * u →
        deriv observe x = A * (1 - sign * v / Real.sqrt 3) * u ∧
        0 ≤ deriv observe x) := by
  dsimp only
  intro x r u hρ hv hρ' hv'
  let ρ := p.density x
  let v := p.velocity x
  let d := 1-v^2
  let γ := d ^ (-1 / 2 : ℝ)
  let A := factor p x
  have hv2 : v^2 < 1 := by
    change |v| < 1 at hv
    simpa using (sq_lt_sq₀ (abs_nonneg v) (by norm_num : (0:ℝ) ≤ 1)).2 hv
  have hd : 0 < d := sub_pos.mpr hv2
  have hA : 0 < A := by
    exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hρ _))
      (Real.rpow_pos_of_pos hd _)
  have hD : HasDerivAt (fun t => 1-p.velocity t^2) (d * (-2*v*u)) x := by
    convert (hv'.pow 2).const_sub 1 using 1
    dsimp [d, v]
    ring
  have hDinv : HasDerivAt (fun t => (1-p.velocity t^2)⁻¹)
      (2*v*u*d⁻¹) x := by
    convert hD.inv hd.ne' using 1
    change 2*v*u*d⁻¹ = -(d*(-2*v*u))/d^2
    field_simp [hd.ne']
  have hE : HasDerivAt (energy p)
      (ρ*r*((4/3)*d⁻¹ - 1/3) + ρ*((4/3)*(2*v*u*d⁻¹))) x := by
    have h := hρ'.mul ((hDinv.const_mul (4/3)).sub_const (1/3))
    convert h using 1
    funext t
    rfl
  have hJ : HasDerivAt (momentum p)
      ((4/3)*ρ*d⁻¹*(v*r+(1+v^2)*u)) x := by
    have h := (((hρ'.const_mul (4/3)).mul hDinv).mul hv')
    convert h using 1
    · rfl
    · dsimp [ρ, v, d]
      field_simp [show (1-p.velocity x^2) ≠ 0 from hd.ne']
      ring
  have hPowerDeriv := hasDerivAt_rpow_relative hρ hρ' (3/4)
  have hNegativePower := hasDerivAt_rpow_relative hρ hρ' (-1/4)
  have hLorentz := hasDerivAt_rpow_relative (f := fun t => 1 - p.velocity t^2) hd hD (-1/2)
  have hρpow : ρ ^ (3/4 : ℝ) = ρ ^ (-1/4 : ℝ) * ρ := by
    rw [show (3/4 : ℝ) = -1/4 + 1 by norm_num, Real.rpow_add_one hρ.ne']
  have hFactor : HasDerivAt (factor p) (A * (-r/4+v*u)) x := by
    convert (hNegativePower.mul hLorentz).const_mul (3/4) using 1
    · funext t
      simp [factor, mul_assoc]
    · change (3/4)*ρ ^ (-1/4 : ℝ)*γ * (-r/4+v*u) =
        (3/4)*(ρ ^ (-1/4 : ℝ)*((-1/4)*r)*γ +
          ρ ^ (-1/4 : ℝ)*(γ*((-1/2)*(-2*v*u))))
      ring
  have hEntropy : HasDerivAt (entropy p) (-A * (deriv (energy p) x -
      v * deriv (momentum p) x)) x := by
    rw [hE.deriv, hJ.deriv]
    convert (hPowerDeriv.mul hLorentz).neg using 1
    · rfl
    · change -((3/4)*ρ ^ (-1/4 : ℝ)*γ) *
        (ρ*r*((4/3)*d⁻¹ - 1/3) + ρ*((4/3)*(2*v*u*d⁻¹)) -
          v*((4/3)*ρ*d⁻¹*(v*r+(1+v^2)*u))) =
        -(ρ ^ (3/4 : ℝ)*((3/4)*r)*γ + ρ ^ (3/4 : ℝ)*(γ*((-1/2)*(-2*v*u))))
      rw [hρpow]
      dsimp [d]
      field_simp [show (1-v^2) ≠ 0 from hd.ne']
      ring
  have hEnergyDual : HasDerivAt (dualEnergy p) (A*(r/4-v*u)) x := by
    convert hFactor.neg using 1
    · rfl
    · ring
  have hMomentumDual : HasDerivAt (dualMomentum p) (A*(u-v*r/4)) x := by
    convert hFactor.mul hv' using 1
    · rfl
    · change A*(u-v*r/4) = A*(-r/4+v*u)*v + A*(d*u)
      dsimp [d]
      ring
  refine ⟨hEntropy, hEnergyDual, hMomentumDual, ?_, ?_, ?_⟩
  · rw [hEnergyDual.deriv, hMomentumDual.deriv, hE.deriv, hJ.deriv]
    change A*(r/4-v*u) * (ρ*r*((4/3)*d⁻¹ - 1/3) + ρ*((4/3)*(2*v*u*d⁻¹))) +
      A*(u-v*r/4) * ((4/3)*ρ*d⁻¹*(v*r+(1+v^2)*u)) =
      A*ρ*normalizedHessian v r u
    unfold normalizedHessian
    dsimp [d]
    field_simp [show (1-v^2) ≠ 0 from hd.ne']
    ring
  · intro hnonzero
    apply mul_pos (mul_pos hA hρ)
    have hSq : normalizedHessian v r u =
        (r/2+(2/3)*v*u)^2 + (4/9)*(3-v^2)*u^2 := by
      unfold normalizedHessian
      ring
    rw [hSq]
    by_cases hu : u = 0
    · have hr : r ≠ 0 := hnonzero.resolve_right (not_not.mpr hu)
      rw [hu]
      simp only [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, add_zero]
      exact sq_pos_of_ne_zero (div_ne_zero hr (by norm_num : (2:ℝ) ≠ 0))
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (mul_pos (by norm_num) (by linarith)) (sq_pos_of_ne_zero hu))
  · intro sign hsign hu hr
    have hrt : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hgreater : 1 < Real.sqrt 3 :=
      (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).2 (by norm_num)
    have hsignv : sign*v ≤ 1 := by
      have hvBound := abs_lt.mp (show |v| < 1 from hv)
      rcases hsign with h | h <;> rw [h] <;> linarith [hvBound.1, hvBound.2]
    have hcoef : 0 ≤ 1 - sign*v/Real.sqrt 3 :=
      sub_nonneg.mpr ((div_le_iff₀ hrt).2 (by linarith))
    have hFinal : deriv (dualMomentum p) x = A*(1-sign*v/Real.sqrt 3)*u := by
      rw [hMomentumDual.deriv, hr]
      field_simp [hrt.ne']
    exact ⟨hFinal, hFinal.symm ▸ mul_nonneg (mul_nonneg hA.le hcoef) hu⟩

end D5.S3.Quantum.Analysis.NullConeGravity.RadiationAcousticEntropy
