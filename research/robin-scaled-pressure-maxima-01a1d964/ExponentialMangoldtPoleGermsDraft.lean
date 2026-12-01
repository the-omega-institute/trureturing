import D5.S3.Weil.Mertens.IntegratedExplicit.CompleteMangoldtAtOne
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! The exponential Mangoldt transform inherits its right-half-plane
continuation and principal parts from the completed ramp transform. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Complex Filter Set
open scoped Topology

namespace D5.S3.Weil.Mertens.IntegratedExplicit.ExponentialMangoldtPoleGermsDraft

open CompleteMangoldtAtOne (completed completed_disk_cauchy)

private def factor (s : ℂ) : ℂ := s * (s - 1) * Complex.Gamma s

private def baseline (s : ℂ) : ℂ := s * Complex.Gamma s - (2 : ℂ) ^ (1 - s)

private def correction (s : ℂ) : ℂ :=
  dslope baseline 1 s - (1 + (Real.eulerMascheroniConstant : ℂ)) * s * Complex.Gamma s

/-- The centered Mellin transform with its entire low-argument integral added back. -/
def centeredCore (s : ℂ) : ℂ := factor s * completed s + correction s

private theorem right_open : IsOpen {s : ℂ | 0 < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem gamma_differentiable {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gamma s := by
  apply Complex.differentiableAt_Gamma
  intro n hn
  rw [hn, Complex.neg_re, Complex.natCast_re] at hs
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem gamma_analytic {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ Complex.Gamma s :=
  (show DifferentiableOn ℂ Complex.Gamma {s : ℂ | 0 < s.re} from
    fun _ h => (gamma_differentiable h).differentiableWithinAt).analyticAt (right_open.mem_nhds hs)

private theorem factor_analytic {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ factor s :=
  (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul (gamma_analytic hs)

private theorem baseline_analytic {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ baseline s := by
  have hp : AnalyticAt ℂ (fun w : ℂ => (2 : ℂ) ^ (1 - w)) s := by
    simp only [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
    exact (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).cexp
  exact (analyticAt_id.mul (gamma_analytic hs)).sub hp

private theorem analytic_dslope_of_on_halfPlane {f : ℂ → ℂ}
    (hf : ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ f s)
    {a s : ℂ} (ha : 0 < a.re) (hs : 0 < s.re) : AnalyticAt ℂ (dslope f a) s := by
  have hd : DifferentiableOn ℂ f {s : ℂ | 0 < s.re} :=
    fun w hw => (hf w hw).differentiableAt.differentiableWithinAt
  exact ((Complex.differentiableOn_dslope (right_open.mem_nhds ha)).mpr hd).analyticAt
    (right_open.mem_nhds hs)

private theorem correction_analytic {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ correction s := by
  have hd := analytic_dslope_of_on_halfPlane (fun _ => baseline_analytic)
    (a := (1 : ℂ)) (by simp) hs
  exact hd.sub ((analyticAt_const.mul analyticAt_id).mul (gamma_analytic hs))

theorem centeredCore_eq {s : ℂ} (hs : s ≠ 1) :
    centeredCore s = -Complex.Gamma s * deriv riemannZeta s / riemannZeta s -
      (2 : ℂ) ^ (1 - s) / (s - 1) := by
  have hoff := completed_disk_cauchy.1.1 s hs
  have hb : baseline 1 = 0 := by simp [baseline, Complex.Gamma_one]
  rw [centeredCore, correction, hoff, dslope_of_ne _ hs, slope_def_field, hb, sub_zero]
  unfold factor baseline CompleteMangoldtLaurent.transform
  have hs1 := sub_ne_zero.mpr hs
  by_cases h0 : s = 0
  · subst s
    norm_num [Complex.Gamma_zero]
  · field_simp [hs1, h0]
    push_cast
    ring

theorem centeredCore_analytic {s : ℂ} (hs : 0 < s.re) (hz : riemannZeta s ≠ 0) :
    AnalyticAt ℂ centeredCore s := by
  have h0 : s ≠ 0 := by intro h; simp [h] at hs
  exact ((factor_analytic hs).mul (completed_disk_cauchy.1.2.2.1 s h0 hz)).add
    (correction_analytic hs)

/-- A zeta zero of any multiplicity supplies a genuine simple exponential
Mangoldt pole with residue minus its multiplicity times Gamma. -/
theorem centeredCore_laurent {ρ : ℂ} (hρ : 0 < ρ.re) (hz : riemannZeta ρ = 0) :
    -(analyticOrderNatAt riemannZeta ρ : ℂ) * Complex.Gamma ρ ≠ 0 ∧
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H ρ ∧
      ∀ᶠ s in 𝓝[≠] ρ, centeredCore s =
        (-(analyticOrderNatAt riemannZeta ρ : ℂ) * Complex.Gamma ρ) / (s - ρ) + H s := by
  let m := analyticOrderNatAt riemannZeta ρ
  let c := (m : ℂ) / (ρ * (1 - ρ))
  have hρ0 : ρ ≠ 0 := by intro h; simp [h] at hρ
  have hρ1 : ρ ≠ 1 := by intro h; subst ρ; exact riemannZeta_one_ne_zero hz
  obtain ⟨hm, _, H₀, ha, hgerm⟩ :=
    CompleteMangoldtLaurent.transform_integral_and_zero_germs.2 ρ hz
  have hc : c * factor ρ = -(m : ℂ) * Complex.Gamma ρ := by
    have hρd := sub_ne_zero.mpr hρ1.symm
    dsimp only [c, factor]
    field_simp [hρ0, hρd]
    ring
  let H := fun s => c * dslope factor ρ s + factor s * H₀ s + correction s
  refine ⟨mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hm))
    (Complex.Gamma_ne_zero_of_re_pos hρ), H, ?_, ?_⟩
  · exact ((analyticAt_const.mul
      (analytic_dslope_of_on_halfPlane (fun _ => factor_analytic) hρ hρ)).add
      ((factor_analytic hρ).mul ha)).add (correction_analytic hρ)
  · filter_upwards [hgerm, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (continuousAt_id.eventually_ne hρ1)] with s hform hs hs1
    have hsρ : s ≠ ρ := hs
    have hden := sub_ne_zero.mpr hsρ
    rw [centeredCore, completed_disk_cauchy.1.1 s hs1, hform, ← hc]
    dsimp only [H, c]
    rw [dslope_of_ne _ hsρ, slope_def_field]
    field_simp [hden]
    ring

end D5.S3.Weil.Mertens.IntegratedExplicit.ExponentialMangoldtPoleGermsDraft
