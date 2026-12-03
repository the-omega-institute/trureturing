/- GID: D5/S3/Analytic/PetojevicTamura/Contour/SelbergLeftFormula
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact weighted ramp identity with the left contour integral. -/

-- Mathematical precedent: GoldbachLean (Steve Hubbard).
-- Source at https://github.com/sthubbar/goldbach-lean/tree/05fe86a4649a4bb2728244a8805ec6bbc822d250/entries/languascozaccagnini2012/LeanLab/
--   PNTPort/ExplicitPsi1/Final.lean
--   PNTPort/Selberg/LeftLine.lean
-- Local specialization of explicit_formula_psi1 and rem_eq to x = exp v.
-- License and notice: docs/reports/third-party/goldbach-lean/.
import D5.S3.Analytic.PetojevicTamura.Contour.SelbergGoodHeights
import D5.S3.Analytic.PetojevicTamura.Selberg.ZeroWeights

namespace PetojevicTamura.SelbergPort

open Complex MeasureTheory
open scoped Real
open LeanLab.PNTPort.ExplicitPsi1

local notation "ζ" => riemannZeta

private theorem logDeriv_at_zero : deriv ζ 0 / ζ 0 = (Real.log (2 * Real.pi) : ℂ) := by
  rw [deriv_riemannZeta_zero, riemannZeta_zero]
  have hlog : Complex.log (2 * (Real.pi : ℂ)) = (Real.log (2 * Real.pi) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_log Real.two_pi_pos.le]
  rw [hlog]
  ring

private theorem exp_mul_cpow (v : ℝ) (s : ℂ) :
    (Real.exp v : ℂ) * (Real.exp v : ℂ) ^ s = cexp ((v : ℂ) * (s + 1)) := by
  rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]), ← Complex.exp_add]
  congr 1
  ring

theorem leftLineFormula_of_explicitInputs (good : GoodHorizontalHeights)
    (weights : Summable (fun ρ : NZs => hw ρ.1)) : LeftLineFormula := by
  intro v
  have h := explicit_formula_psi1_from_inputs good weights (Real.exp_pos v)
  rw [logDeriv_at_zero] at h
  have hterm (ρ : NZs) : (Real.exp v : ℂ) * zterm (Real.exp v) ρ.1 = ztE v ρ.1 := by
    unfold zterm ztE
    rw [← exp_mul_cpow]
    ring
  have hline : (Real.exp v : ℂ) * (∫ t : ℝ, F (Real.exp v) (sl t)) = ∫ t : ℝ, fl v t := by
    rw [← integral_const_mul]
    congr 1
    funext t
    unfold F fl Fg
    rw [← exp_mul_cpow]
    ring
  have hsum : (Real.exp v : ℂ) * (∑' ρ : NZs, zterm (Real.exp v) ρ.1) = ∑' ρ : NZs, ztE v ρ.1 := by
    rw [← tsum_mul_left]
    exact tsum_congr hterm
  have hscaled := congrArg ((Real.exp v : ℂ) * ·) h
  simp only [mul_add, mul_sub] at hscaled
  rw [hsum, mul_left_comm _ (1 / (2 * Real.pi) : ℂ), hline] at hscaled
  have hmain : Real.exp (2 * v) = Real.exp v * Real.exp v := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold Rem psi1
  rw [hmain]
  push_cast
  have hkernel : w1 = LeanLab.PNTPort.ZetaZeros.w1 := by
    funext y
    unfold w1 LeanLab.PNTPort.ZetaZeros.w1
    rfl
  rw [hkernel]
  simp only [Complex.ofReal_exp] at hscaled
  linear_combination hscaled

/-- The exact left-line formula, for all real logarithmic arguments. -/
theorem leftLineFormula : LeftLineFormula :=
  leftLineFormula_of_explicitInputs goodHorizontalHeights summableActualZeroWeights

end PetojevicTamura.SelbergPort
