/- GID: D5/S3/Analysis/RayTransportSquare
   generality: G
   mirror-B: none(waiver:no-external-blueprint-binding)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The real transport pairing is a negative square and detects vanishing ray integrals. -/

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Omega original.

The averaged second transport coefficient determines whether every line integral vanishes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory

namespace Omega

universe u

/-- The topology and measurable structure of the ray labels. -/
structure RayLabelSpace where
  Label : Type u
  [labelTopology : TopologicalSpace Label]
  [labelMeasurable : MeasurableSpace Label]

attribute [instance] RayLabelSpace.labelTopology RayLabelSpace.labelMeasurable

/-- The integrated second transport coefficient over the measure of the ray labels. -/
def rayTransportReadout (p : RayLabelSpace.{u})
    (input : Measure p.Label × ℝ × ℝ × (p.Label → ℝ → ℝ)) : ℝ :=
  ∫ x, -(1 / 2 : ℝ) * (∫ s in input.2.1..input.2.2.1,
    input.2.2.2 x s * (∫ t in input.2.1..s, input.2.2.2 x t)) ∂input.1

private theorem ray_transport_pointwise (a b : ℝ) {q : ℝ → ℝ} (hq : Continuous q) :
    -(1 / 2 : ℝ) * (∫ s in a..b, q s * (∫ t in a..s, q t)) =
      -(1 / 4 : ℝ) * (∫ t in a..b, q t) ^ 2 := by
  let F (s : ℝ) := ∫ t in a..s, q t
  have hF (s : ℝ) : HasDerivAt F (q s) s :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable a s)
      hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
  have hF_cont : Continuous F := continuous_iff_continuousAt.2 fun s => (hF s).continuousAt
  have hDiff (s : ℝ) : HasDerivAt (fun t => F t ^ 2 / 2) (q s * F s) s := by
    convert ((hF s).pow 2).div_const 2 using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hDiff s)
    ((hq.mul hF_cont).intervalIntegrable a b)
  have hFa : F a = 0 := intervalIntegral.integral_same
  rw [h, hFa]
  change -(1 / 2 : ℝ) * ((∫ t in a..b, q t) ^ 2 / 2 - 0 ^ 2 / 2) = _
  ring

/-- The averaged transport coefficient is minus one quarter of the mean squared real
ray integral. On a measure positive on all nonempty open sets, its vanishing detects
zero ray integrals at every label. -/
theorem ray_transport_readout_eq_neg_square_and_zero_iff (p : RayLabelSpace.{u}) :
    let observe := rayTransportReadout p
    ∀ (μ : Measure p.Label) [μ.IsOpenPosMeasure] (a b : ℝ) (q : p.Label → ℝ → ℝ),
      (∀ x, Continuous (q x)) →
      Continuous (fun x => ∫ t in a..b, q x t) →
      Integrable (fun x => (∫ t in a..b, q x t) ^ 2) μ →
      observe (μ, a, b, q) = -(1 / 4 : ℝ) * (∫ x, (∫ t in a..b, q x t) ^ 2 ∂μ) ∧
      (observe (μ, a, b, q) = 0 ↔ ∀ x, (∫ t in a..b, q x t) = 0) := by
  dsimp only
  intro μ hμ a b q hq hL hL2
  have hEq : rayTransportReadout p (μ, a, b, q) =
      -(1 / 4 : ℝ) * (∫ x, (∫ t in a..b, q x t) ^ 2 ∂μ) := by
    unfold rayTransportReadout
    simp only
    calc
      _ = ∫ x, -(1 / 4 : ℝ) * (∫ t in a..b, q x t) ^ 2 ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => ray_transport_pointwise a b (hq x))
      _ = _ := integral_const_mul ..
  refine ⟨hEq, ?_⟩
  rw [hEq]
  constructor
  · intro hZero x
    by_contra hx
    have hPos := integral_pos_of_integrable_nonneg_nonzero (hL.pow 2) hL2
      (fun y => sq_nonneg (∫ t in a..b, q y t)) (pow_ne_zero 2 hx)
    change 0 < (∫ y, (∫ t in a..b, q y t) ^ 2 ∂μ) at hPos
    linarith
  · intro hZero
    simp [hZero]

end Omega
