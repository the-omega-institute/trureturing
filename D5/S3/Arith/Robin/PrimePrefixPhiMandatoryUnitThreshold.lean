/- GID: D5/S3/Arith/Robin/PrimePrefixPhiMandatoryUnitThreshold
   generality: G
   mirror-B: D5/B/S3/Arith/Robin/PrimePrefixPhiMandatoryUnitThreshold
   mirror-E: none(waiver:analytic-inequality)
   anchors: []
   utility: none
   digest: A fixed genuine unit atom strictly increases the exact three-point positive Laplace error of the literal Phi curvature; a genuine two-atom positive measure with precisely that unit mass attains the new bound on one common compact-unit window. -/

import D5.S3.Arith.Robin.PrimePrefixPhiFourthDerivativeObstruction
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic

/-!
The literal actualPhi and its first derivative remain the original
PrimorialGlobalLaplaceEnvelope supplier. The common negative-fourth-derivative
interval is consumed from PrimePrefixPhiFourthDerivativeObstruction.result.
Private moment/derivative and integrated-square/atomic helper bodies reuse that
staged supplier, with its PrimePrefixPhiCurvature and original
PrimorialFirstOrderConcentrationCounterexample attribution preserved.
The new restriction-to-the-complement-of-zero bridge retains the actual fixed
unit mass. Its stronger sharp threshold and genuine attaining measure realize
the zero-negative-Jordan-mass branch of actual-prefix theory section 461.
The complete signed optimum and actual arithmetic node supplier remain open.
-/

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set Filter MeasureTheory
open scoped Topology Interval
namespace D5.S3.Arith.Robin.PrimePrefixPhiMandatoryUnitThreshold
open D5.S3.Arith.Robin.PrimorialGlobalLaplaceEnvelope
open PrimePrefixPhiFourthDerivativeObstruction (continuous_second curvature_strict_concavity
  positive_laplace_logconvex sharp_error_lower sharp_data positive_atom_attains atom_kernel_integrable)

theorem atom_kernel_integral {τ w : ℝ} (hw : 0 ≤ w) (v : ℝ) :
    (∫ t : ℝ, Real.exp (-v*t) ∂(ENNReal.ofReal w • Measure.dirac τ)) =
      w*Real.exp (-v*τ) := by
  simp only [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal hw, smul_eq_mul]

private theorem restricted_laplace_integral {μ : Measure ℝ} {unit : ℝ}
    (hu : 0 ≤ unit) (hunit : μ {(0 : ℝ)} = ENNReal.ofReal unit) (v : ℝ)
    (hi : Integrable (fun t : ℝ => Real.exp (-v*t)) μ) :
    (∫ t : ℝ, Real.exp (-v*t) ∂(μ.restrict {(0 : ℝ)}ᶜ)) =
      (∫ t : ℝ, Real.exp (-v*t) ∂μ) - unit := by
  have hi0 : Integrable (fun t : ℝ => Real.exp (-v*t)) (μ.restrict {(0 : ℝ)}) :=
    hi.restrict
  have hic : Integrable (fun t : ℝ => Real.exp (-v*t))
      (μ.restrict {(0 : ℝ)}ᶜ) := hi.restrict
  have hsplit : μ.restrict {(0 : ℝ)} + μ.restrict {(0 : ℝ)}ᶜ = μ :=
    Measure.restrict_add_restrict_compl (measurableSet_singleton (0 : ℝ))
  have hzero : (∫ t : ℝ, Real.exp (-v*t) ∂(μ.restrict {(0 : ℝ)})) = unit := by
    rw [Measure.restrict_singleton, hunit]
    simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hu,
      mul_zero, Real.exp_zero, smul_eq_mul, mul_one]
  have htotal : (∫ t : ℝ, Real.exp (-v*t) ∂μ) =
      unit + (∫ t : ℝ, Real.exp (-v*t) ∂(μ.restrict {(0 : ℝ)}ᶜ)) := by
    calc
      _ = ∫ t : ℝ, Real.exp (-v*t)
            ∂(μ.restrict {(0 : ℝ)} + μ.restrict {(0 : ℝ)}ᶜ) := by rw [hsplit]
      _ = _ := by rw [integral_add_measure hi0 hic, hzero]
  linarith

private theorem threshold_shift {x y z unit : ℝ}
    (hs : 0 < 2*y+x+z) (hsa : 0 < 2*y+x+z-4*unit) :
    ((y-unit)^2-(x-unit)*(z-unit))/(2*y+x+z-4*unit) -
        (y^2-x*z)/(2*y+x+z) =
      unit*(x-z)^2/((2*y+x+z)*(2*y+x+z-4*unit)) := by
  rw [div_sub_div _ _ hsa.ne' hs.ne', mul_comm (2*y+x+z-4*unit) (2*y+x+z)]
  congr 1
  ring

private theorem unit_atom_integrable (unit τ w v : ℝ) :
    Integrable (fun t : ℝ => Real.exp (-v*t))
      (ENNReal.ofReal unit • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal w • Measure.dirac τ) := by
  exact (atom_kernel_integrable 0 unit v).add_measure (atom_kernel_integrable τ w v)

private theorem unit_atom_integral {unit τ w : ℝ} (hu : 0 ≤ unit) (hw : 0 ≤ w)
    (v : ℝ) :
    (∫ t : ℝ, Real.exp (-v*t) ∂(ENNReal.ofReal unit • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal w • Measure.dirac τ)) = unit+w*Real.exp (-v*τ) := by
  rw [integral_add_measure (atom_kernel_integrable 0 unit v)
    (atom_kernel_integrable τ w v), atom_kernel_integral hu, atom_kernel_integral hw]
  simp only [mul_zero, Real.exp_zero, mul_one]

private theorem unit_atom_mass (unit w : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (ENNReal.ofReal unit • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal w • Measure.dirac τ) {(0 : ℝ)} = ENNReal.ofReal unit := by
  simp [Measure.add_apply, Measure.smul_apply, hτ.ne']

/-- On one common compact-unit window of the literal curvature, the true fixed
unit mass gives a strictly stronger exact three-point error, and a genuine positive
two-atom measure with precisely that unit mass attains it. -/
theorem result :
    ∀ c aMax : ℝ, 0 < c → 0 ≤ aMax → aMax < c/2 →
      ∃ η : ℝ, 0 < η ∧
        ∀ p q unit : ℝ, 0 < p → p < q → q < η → 0 ≤ unit → unit ≤ aMax →
          let m : ℝ := (p+q)/2
          let x : ℝ := c*deriv (deriv actualPhi) p
          let y : ℝ := c*deriv (deriv actualPhi) m
          let z : ℝ := c*deriv (deriv actualPhi) q
          let S : ℝ := 2*y+x+z
          let K : ℝ := (y^2-x*z)/S
          let Ka : ℝ := ((y-unit)^2-(x-unit)*(z-unit))/(S-4*unit)
          0 < K ∧ 0 < Ka ∧
          Ka-K = unit*(x-z)^2/(S*(S-4*unit)) ∧
          (0 < unit → K < Ka) ∧
          (∀ μ : Measure ℝ, μ {(0 : ℝ)} = ENNReal.ofReal unit →
            Integrable (fun t : ℝ => Real.exp (-p*t)) μ →
            Integrable (fun t : ℝ => Real.exp (-q*t)) μ →
            Integrable (fun t : ℝ => Real.exp (-m*t)) μ →
            Ka ≤ |x-(∫ t : ℝ, Real.exp (-p*t) ∂μ)| ∨
            Ka ≤ |y-(∫ t : ℝ, Real.exp (-m*t) ∂μ)| ∨
            Ka ≤ |z-(∫ t : ℝ, Real.exp (-q*t) ∂μ)|) ∧
          ∃ τ w : ℝ, 0 < τ ∧ 0 < w ∧
            (ENNReal.ofReal unit • Measure.dirac (0 : ℝ) +
              ENNReal.ofReal w • Measure.dirac τ) {(0 : ℝ)} = ENNReal.ofReal unit ∧
            (∀ v : ℝ, Integrable (fun t : ℝ => Real.exp (-v*t))
              (ENNReal.ofReal unit • Measure.dirac (0 : ℝ) +
                ENNReal.ofReal w • Measure.dirac τ)) ∧
            (∀ v : ℝ, (∫ t : ℝ, Real.exp (-v*t)
              ∂(ENNReal.ofReal unit • Measure.dirac (0 : ℝ) +
                ENNReal.ofReal w • Measure.dirac τ)) = unit+w*Real.exp (-v*τ)) ∧
            |x-(∫ t : ℝ, Real.exp (-p*t)
              ∂(ENNReal.ofReal unit • Measure.dirac (0 : ℝ) +
                ENNReal.ofReal w • Measure.dirac τ))| = Ka ∧
            |y-(∫ t : ℝ, Real.exp (-m*t)
              ∂(ENNReal.ofReal unit • Measure.dirac (0 : ℝ) +
                ENNReal.ofReal w • Measure.dirac τ))| = Ka ∧
            |z-(∫ t : ℝ, Real.exp (-q*t)
              ∂(ENNReal.ofReal unit • Measure.dirac (0 : ℝ) +
                ENNReal.ofReal w • Measure.dirac τ))| = Ka := by
  intro c aMax hc hMax0 hMax
  obtain ⟨hB0, _, _, η0, hη0, hsign, _⟩ :=
    D5.S3.Arith.Robin.PrimePrefixPhiFourthDerivativeObstruction.result
  have hbudget0 : aMax < c*deriv (deriv actualPhi) 0 := by
    rw [hB0]
    nlinarith
  have hbudget : ∀ᶠ v in 𝓝 (0 : ℝ), aMax < c*deriv (deriv actualPhi) v :=
    continuous_const.continuousAt.eventually_lt
      (continuous_const.mul continuous_second).continuousAt hbudget0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hbudget
  let η : ℝ := min η0 δ
  have hη : 0 < η := lt_min hη0 hδ
  have hsignη (v : ℝ) (hv : 0 < v) (hvη : v < η) :=
    hsign v hv (hvη.trans_le (min_le_left η0 δ))
  have hconc : StrictConcaveOn ℝ (Ioo 0 η) (deriv (deriv actualPhi)) :=
    curvature_strict_concavity (fun v hv hvη => (hsignη v hv hvη).2.2)
  have hanti : StrictAntiOn (deriv (deriv actualPhi)) (Ioo 0 η) :=
    strictAntiOn_of_deriv_neg (convex_Ioo (0 : ℝ) η)
      continuous_second.continuousOn
      (fun v hv => (hsignη v (interior_subset hv).1 (interior_subset hv).2).2.1)
  refine ⟨η, hη, ?_⟩
  intro p q unit hp hpq hqη hu hunitMax
  let m : ℝ := (p+q)/2
  let x : ℝ := c*deriv (deriv actualPhi) p
  let y : ℝ := c*deriv (deriv actualPhi) m
  let z : ℝ := c*deriv (deriv actualPhi) q
  let S : ℝ := 2*y+x+z
  let K : ℝ := (y^2-x*z)/S
  let Ka : ℝ := ((y-unit)^2-(x-unit)*(z-unit))/(S-4*unit)
  have hpη : p < η := hpq.trans hqη
  have hbp : aMax < x := by
    apply hball
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hp] using
      hpη.trans_le (min_le_right η0 δ)
  have hbq : aMax < z := by
    apply hball
    simpa only [Real.dist_eq, sub_zero, abs_of_pos (hp.trans hpq)] using
      hqη.trans_le (min_le_right η0 δ)
  have hxunit : 0 < x-unit := by linarith
  have hzunit : 0 < z-unit := by linarith
  have hx : 0 < x := by linarith
  have hz : 0 < z := by linarith
  have hsp : p ∈ Ioo (0 : ℝ) η := ⟨hp, hpη⟩
  have hsq : q ∈ Ioo (0 : ℝ) η := ⟨hp.trans hpq, hqη⟩
  have hxz : z < x := mul_lt_mul_of_pos_left (hanti hsp hsq hpq) hc
  have hmraw := hconc.2 hsp hsq hpq.ne (by norm_num : (0 : ℝ) < 1/2)
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ)+1/2 = 1)
  simp only [smul_eq_mul] at hmraw
  have hmarg : (1/2 : ℝ)*p+(1/2 : ℝ)*q = m := by dsimp [m]; ring
  rw [hmarg] at hmraw
  have hmaverage : (deriv (deriv actualPhi) p+deriv (deriv actualPhi) q)/2 <
      deriv (deriv actualPhi) m := by linarith
  have hxyz : (x+z)/2 < y := by
    have h := mul_lt_mul_of_pos_left hmaverage hc
    dsimp [x, y, z]
    nlinarith
  have hxyzunit : ((x-unit)+(z-unit))/2 < y-unit := by linarith
  have hK : 0 < K := (sharp_data hx hz hxyz).1
  have hdenEq : 2*(y-unit)+(x-unit)+(z-unit) = S-4*unit := by dsimp [S]; ring
  have hdata : 0 < Ka ∧ 0 < y-unit-Ka ∧
      (y-unit-Ka)^2 = ((x-unit)+Ka)*((z-unit)+Ka) := by
    dsimp only [Ka]
    rw [←hdenEq]
    exact sharp_data hxunit hzunit hxyzunit
  obtain ⟨hKa, hyKa, hidentity⟩ := hdata
  have hS : 0 < S := by dsimp [S]; linarith
  have hSa : 0 < S-4*unit := by dsimp [S]; linarith
  have hshift : Ka-K = unit*(x-z)^2/(S*(S-4*unit)) :=
    threshold_shift hS hSa
  refine ⟨hK, hKa, hshift, ?_, ?_, ?_⟩
  · intro hunit
    have hsqpos : 0 < (x-z)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxz.ne')
    have hgap : 0 < unit*(x-z)^2/(S*(S-4*unit)) :=
      div_pos (mul_pos hunit hsqpos) (mul_pos hS hSa)
    rw [←hshift] at hgap
    exact sub_pos.mp hgap
  · intro μ hmass hip hiq him
    let ν : Measure ℝ := μ.restrict {(0 : ℝ)}ᶜ
    have hCS := positive_laplace_logconvex ν p q hip.restrict hiq.restrict him.restrict
    have hZ : 0 ≤ ∫ t : ℝ, Real.exp (-q*t) ∂ν :=
      integral_nonneg (fun t => (Real.exp_pos _).le)
    have hlower := sharp_error_lower (x := x-unit) (y := y-unit) (z := z-unit)
      (K := Ka) (add_pos hxunit hKa) hyKa hZ hidentity hCS
    have hrp := restricted_laplace_integral hu hmass p hip
    have hrq := restricted_laplace_integral hu hmass q hiq
    have hrm := restricted_laplace_integral hu hmass m him
    change Ka ≤ |(x-unit)-(∫ t : ℝ, Real.exp (-p*t)
        ∂(μ.restrict {(0 : ℝ)}ᶜ))| ∨
      Ka ≤ |(y-unit)-(∫ t : ℝ, Real.exp (-m*t)
        ∂(μ.restrict {(0 : ℝ)}ᶜ))| ∨
      Ka ≤ |(z-unit)-(∫ t : ℝ, Real.exp (-q*t)
        ∂(μ.restrict {(0 : ℝ)}ᶜ))| at hlower
    rw [hrp, hrm, hrq] at hlower
    simpa only [sub_sub_sub_cancel_right] using hlower
  · obtain ⟨τ, w, hτ, hw, hA, hB, hM⟩ := positive_atom_attains hpq
      (by linarith : z-unit < x-unit) (add_pos hxunit hKa) (add_pos hzunit hKa)
      hyKa hidentity
    refine ⟨τ, w, hτ, hw, unit_atom_mass unit w hτ,
      fun v => unit_atom_integrable unit τ w v,
      fun v => unit_atom_integral hu hw.le v, ?_, ?_, ?_⟩
    · rw [unit_atom_integral hu hw.le p, hA,
        show x-(unit+(x-unit+Ka)) = -Ka by ring, abs_neg, abs_of_pos hKa]
    · rw [unit_atom_integral hu hw.le m, hM,
        show y-(unit+(y-unit-Ka)) = Ka by ring, abs_of_pos hKa]
    · rw [unit_atom_integral hu hw.le q, hB,
        show z-(unit+(z-unit+Ka)) = -Ka by ring, abs_neg, abs_of_pos hKa]

end D5.S3.Arith.Robin.PrimePrefixPhiMandatoryUnitThreshold
