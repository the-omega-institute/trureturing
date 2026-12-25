/- GID: D5/S3/Analytic/PetojevicTamura/Selberg/SelbergSupply
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Selberg Supply. -/

-- Mathematical precedent: GoldbachLean (Steve Hubbard).
-- Source at https://github.com/sthubbar/goldbach-lean/tree/05fe86a4649a4bb2728244a8805ec6bbc822d250/entries/languascozaccagnini2012/LeanLab/
--   PNTPort/Selberg/LeftLine.lean
--   PNTPort/Selberg/Sharp3.lean
-- Local interfaces and measurability glue factor the supplier through explicit inputs.
-- License and notice: docs/reports/third-party/goldbach-lean/.
module

public import D5.S3.Analytic.PetojevicTamura.Selberg.SelbergBlocks
public import D5.S3.Analytic.PetojevicTamura.Selberg.SelbergSharp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace PetojevicTamura.SelbergPort

open Complex MeasureTheory

private theorem zetaMeasurable : Measurable riemannZeta := by
  refine measurable_of_measurable_on_compl_singleton (1 : ℂ) ?_
  exact (continuousOn_iff_continuous_domRestrict.mp differentiableOn_riemannZeta.continuousOn).measurable

private theorem leftLineMeasurable : Measurable (fun t : ℝ => Fg (sl t)) := by
  have line : Measurable sl := by unfold sl; fun_prop
  have zeta : Measurable (fun t : ℝ => riemannZeta (sl t)) := zetaMeasurable.comp line
  have derivative : Measurable (fun t : ℝ => deriv riemannZeta (sl t)) :=
    (measurable_deriv riemannZeta).comp line
  exact (derivative.div zeta).neg.div (line.mul (line.add_const 1))

/-- Uniform decay of the exact logarithmic derivative kernel on the left line. -/
@[expose] public def LeftLineDecay : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, ‖Fg (sl t)‖ ≤ A * (1 + ‖t‖) ^ (-(3 / 2 : ℝ))

/-- The exact contour formula for the remainder of the weighted von Mangoldt sum. -/
@[expose] public def LeftLineFormula : Prop :=
  ∀ v : ℝ, Rem v = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, fl v t

private theorem summableZetaTerms (rh : RiemannHypothesis)
    (weights : Summable (fun ρ : NZs => hw ρ.1)) (v : ℝ) :
    Summable (fun ρ : NZs => ztE v ρ.1) := by
  refine Summable.of_norm_bounded (weights.mul_left (Real.exp (3 / 2 * v))) ?_
  intro ρ
  rw [ztE_RH0 rh v ρ.2, norm_mul, norm_mul, norm_cexp_im, mul_one, norm_div,
    Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hw]

public theorem selbergSumBound_of_zeroWindow_and_leftLine
    (rh : RiemannHypothesis)
    (weights : Summable (fun ρ : NZs => hw ρ.1))
    (zeroWindows : ZeroWindowMeanBound)
    (decay : LeftLineDecay) (formula : LeftLineFormula) : SelbergSumBound := by
  have quot := remainderQuotient_of_leftLine leftLineMeasurable decay formula
  have summableBq {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
      Summable (fun ρ : NZs => ‖bq η ρ.1‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ρ => norm_bq_le_hw rh hη hη1 ρ.2)
      (weights.mul_left _)
  exact selbergSumBound_of_sharpMultiplicative
    (sharpMultiplicative_of_zeroWindow_and_remainder rh (summableZetaTerms rh weights)
      summableBq zeroWindows quot)

end PetojevicTamura.SelbergPort
