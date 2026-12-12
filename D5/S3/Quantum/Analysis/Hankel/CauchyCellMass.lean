/- GID: D5/S3/Quantum/Analysis/Hankel/CauchyCellMass
   generality: I
   mirror-B: D5/B/S3/Quantum/Analysis/Hankel/CauchyCellMass
   mirror-E: none(waiver:analytic-inequality)
   anchors: []
   utility: none
   digest: Equal alias mass and unit-lag kernel separation for Cauchy cells. -/

import D5.S3.Analytic.Fourier.ExponentialWindowComparison
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
The wrapped exponential mass and the scalar kernel comparison used in
Appendix H of Omega Unification. The density takes value zero at the seam.
-/

open MeasureTheory Real Set

namespace D5.S3.Quantum.Analysis.Hankel.CauchyCell

/-- The one-sided exponential density on the time axis, with value zero at the seam. -/
noncomputable def density (b t : ℝ) : ℝ :=
  if 0 < t then exp (-t / b) / b else 0

/-- The phase-period-normalized mass of all aliases of a time sample. -/
noncomputable def aliasMass (P b θ : ℝ) : ℝ :=
  P * ∑' j : ℤ, density b (θ + P * j)

/-- Summing the nonnegative alias indices gives the mass on the half-open phase arc. -/
theorem aliasMass_eq_geometric {P b θ : ℝ} (hb : 0 < b) (hθ : θ ∈ Ioc 0 P) :
    aliasMass P b θ = (P / b) * exp (-θ / b) / (1 - exp (-P / b)) := by
  have hP : 0 < P := hθ.1.trans_le hθ.2
  let q := exp (-P / b)
  have hq : |q| < 1 := by
    dsimp [q]
    rw [abs_of_pos (exp_pos _), exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hP) hb
  have hpos : HasSum (fun n : ℕ => density b (θ + P * n))
      ((exp (-θ / b) / b) * (1 - q)⁻¹) := by
    have heq : (fun n : ℕ => density b (θ + P * n)) =
        fun n => exp (-θ / b) / b * q ^ n := by
      funext n
      rw [density, ite_eq_left
        (add_pos_of_pos_of_nonneg hθ.1 (mul_nonneg hP.le (Nat.cast_nonneg n)))]
      dsimp [q]
      rw [← exp_nat_mul]
      have he : -(θ + P * n) / b = -θ / b + (n : ℝ) * (-P / b) := by ring
      rw [he, exp_add]
      ring
    rw [heq]
    exact (hasSum_geometric_of_abs_lt_one hq).mul_left (exp (-θ / b) / b)
  have hneg : HasSum (fun n : ℕ => density b (θ + P * (Int.negSucc n : ℤ))) 0 := by
    have heq : (fun n : ℕ => density b (θ + P * (Int.negSucc n : ℤ))) =
        fun _ => (0 : ℝ) := by
      funext n
      rw [density, ite_eq_right]
      simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
      have h := mul_nonneg hP.le (Nat.cast_nonneg n)
      linarith only [hθ.2, h]
    rw [heq]
    exact hasSum_zero
  have hall : HasSum (fun j : ℤ => density b (θ + P * j))
      ((exp (-θ / b) / b) * (1 - q)⁻¹) := by
    convert hpos.int_rec hneg using 2 with j
    · cases j <;> simp
    · simp
  rw [aliasMass, hall.tsum_eq]
  dsimp [q]
  ring

/-- On the half-open phase arc, unit mass characterizes the explicit logarithmic phase. -/
theorem aliasMass_eq_one_iff {P b θ : ℝ} (hb : 0 < b) (hθ : θ ∈ Ioc 0 P) :
    aliasMass P b θ = 1 ↔ θ = b * log ((P / b) / (1 - exp (-P / b))) := by
  let x := P / b
  let d := 1 - exp (-P / b)
  let c := x / d
  have hP : 0 < P := hθ.1.trans_le hθ.2
  have hx : 0 < x := div_pos hP hb
  have hd : 0 < d := sub_pos.mpr (exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_neg_of_pos hP) hb))
  have hc : 0 < c := div_pos hx hd
  have hval : x * exp (-(b * log c) / b) / d = 1 := by
    have ht : (b * log c) / b = log c := by field_simp
    rw [neg_div, ht, exp_neg, exp_log hc]
    dsimp [c]
    field_simp [hx.ne', hd.ne']
  rw [aliasMass_eq_geometric hb hθ]
  change x * exp (-θ / b) / d = 1 ↔ θ = b * log c
  rw [← hval]
  constructor
  · intro h
    have he : exp (-θ / b) = exp (-(b * log c) / b) :=
      mul_left_cancel₀ hx.ne' ((div_left_inj' hd.ne').mp h)
    exact neg_injective ((div_left_inj' hb.ne').mp (exp_injective he))
  · rintro rfl
    rfl

/-- There is a unique interior phase at which the periodized density has
unit mass after scaling by the phase period. -/
theorem exists_unique_aliasMass_eq_one {P b : ℝ} (hP : 0 < P) (hb : 0 < b) :
    ∃! θ : ℝ, θ ∈ Ioo 0 P ∧ aliasMass P b θ = 1 := by
  let x := P / b
  let d := 1 - exp (-P / b)
  let c := x / d
  have hx : 0 < x := div_pos hP hb
  have harg : -P / b = -x := by dsimp [x]; ring
  have hd : 0 < d := by
    dsimp [d]
    rw [harg]
    exact sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  have hc : 0 < c := div_pos hx hd
  have h1c : 1 < c := by
    apply (lt_div_iff₀ hd).2
    dsimp [d]
    rw [harg]
    linarith only [add_one_lt_exp (neg_ne_zero.mpr hx.ne')]
  have hcexp : c < exp x := by
    apply (div_lt_iff₀ hd).2
    calc
      x < exp x - 1 := by linarith only [add_one_lt_exp hx.ne']
      _ = exp x * d := by
        dsimp [d]
        rw [harg, mul_sub, mul_one, ← exp_add, add_neg_cancel, exp_zero]
  let θ := b * log c
  have hθ : θ ∈ Ioo 0 P := by
    refine ⟨mul_pos hb (log_pos h1c), ?_⟩
    have hlog : log c < x := (log_lt_iff_lt_exp hc).2 hcexp
    calc
      θ < b * x := mul_lt_mul_of_pos_left hlog hb
      _ = P := by dsimp [x]; field_simp
  refine ⟨θ, ⟨hθ, (aliasMass_eq_one_iff hb ⟨hθ.1, hθ.2.le⟩).2 rfl⟩, ?_⟩
  intro ψ hψ
  exact (aliasMass_eq_one_iff hb ⟨hψ.1.1, hψ.1.2.le⟩).1 hψ.2

open D5.S3.Analytic.Fourier.ExponentialWindowComparison (kernel_eq_exponential)

/-- The continuous exponential mixture has the unit-cell Cauchy kernel. -/
theorem integral_density_exp_I {b : ℝ} (hb : 0 < b) (x : ℝ) :
    (∫ t : ℝ, (density b t : ℂ) * Complex.exp (Complex.I * x * t)) =
      (1 - Complex.I * b * x)⁻¹ := by
  have hzero (t : ℝ) (ht : t ∉ Ioi 0) :
      (density b t : ℂ) * Complex.exp (Complex.I * x * t) = 0 := by
    simp [density, show ¬ 0 < t from ht]
  have hin (t : ℝ) (ht : t ∈ Ioi 0) :
      (density b t : ℂ) * Complex.exp (Complex.I * x * t) =
        (D5.S3.Analytic.Fourier.ExponentialWindowComparison.density (2 / (2 * b)) t : ℂ) *
          Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) := by
    have hrate : (2 : ℝ) / (2 * b) = b⁻¹ := by field_simp
    have hdensity : density b t =
        D5.S3.Analytic.Fourier.ExponentialWindowComparison.density (2 / (2 * b)) t := by
      rw [density, ite_eq_left (show 0 < t from ht),
        D5.S3.Analytic.Fourier.ExponentialWindowComparison.density, hrate]
      have harg : -t / b = -b⁻¹ * t := by rw [div_eq_mul_inv]; ring
      rw [div_eq_mul_inv (exp (-t / b)), harg, mul_comm (exp _)]
    have hphase : Complex.I * x * t = (((t * x : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hdensity, hphase]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    setIntegral_congr_fun measurableSet_Ioi hin]
  have hwidth : 2 * b * x / 2 = b * x := by ring
  have htransform := kernel_eq_exponential (A := 2 * b) (by positivity) x 0
  rw [sub_zero, hwidth, Complex.ofReal_mul] at htransform
  simpa only [mul_assoc] using htransform.symm

/-- At unit lag the continuous kernel has strictly smaller norm whenever the alias
mass is at least one. -/
theorem equalMass_kernel_separation {b θ : ℝ} (hb : 0 < b)
    (hmass : 1 ≤ aliasMass (2 * π) b θ) :
    ‖∫ t : ℝ, (density b t : ℂ) * Complex.exp (Complex.I * t)‖ <
      ‖((2 * π : ℝ) : ℂ) * (∑' j : ℤ, (density b (θ + 2 * π * j) : ℂ) *
        Complex.exp (Complex.I * (θ + 2 * π * (j : ℝ) : ℝ)))‖ := by
  let f : ℤ → ℝ := fun j => density b (θ + 2 * π * j)
  have hexp (j : ℤ) :
      Complex.exp (Complex.I * (θ + 2 * π * (j : ℝ) : ℝ)) =
        Complex.exp (Complex.I * θ) := by
    push_cast
    have hh : Complex.I * ((θ : ℂ) + 2 * (π : ℂ) * j) =
        Complex.I * θ + j * (2 * (π : ℂ) * Complex.I) := by ring
    rw [hh, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hfactor : ((2 * π : ℝ) : ℂ) * ((∑' j : ℤ, f j : ℝ) : ℂ) =
      (aliasMass (2 * π) b θ : ℂ) := by
    exact (Complex.ofReal_mul _ _).symm
  simp_rw [hexp]
  change _ < ‖((2 * π : ℝ) : ℂ) * (∑' j : ℤ, (f j : ℂ) *
    Complex.exp (Complex.I * θ))‖
  rw [tsum_mul_right, ← Complex.ofReal_tsum f, ← mul_assoc, hfactor]
  have hint := integral_density_exp_I hb 1
  simp only [Complex.ofReal_one, mul_one] at hint
  rw [hint, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans hmass)]
  have hphase : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re]
  rw [hphase, mul_one]
  have hc : 1 < ‖1 - Complex.I * (b : ℂ)‖ := by
    have hsq : ‖1 - Complex.I * (b : ℂ)‖ ^ 2 = 1 + b ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.mul_im, pow_two]
    nlinarith [sq_pos_of_pos hb, norm_nonneg (1 - Complex.I * (b : ℂ))]
  exact (inv_lt_one_of_one_lt₀ hc).trans_le hmass

end D5.S3.Quantum.Analysis.Hankel.CauchyCell
