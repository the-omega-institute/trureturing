/- Uncompiled source draft for
   D5/S3/Weil/Mertens/IntegratedExplicit/CompleteMangoldtDelayed.lean.
   Uses CompleteMangoldtMoments.draft.patch in this directory. -/

import D5.S3.Weil.Mertens.IntegratedExplicit.CompleteMangoldtAtOne
import D5.S3.Weil.Mertens.IntegratedExplicit.CompleteMangoldtMoments
import Mathlib.NumberTheory.LSeries.Nonvanishing

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
open D5.S3.Arith.Robin.CompleteMertensPeak (U)

namespace D5.S3.Weil.Mertens.IntegratedExplicit.CompleteMangoldtDelayed

/-- The actual complete Mangoldt remainder with a strictly cut-off delay. -/
def J (h u : ℝ) : ℝ :=
  U (Real.exp u) - (Ioi h).indicator (fun v => Real.exp h * U (Real.exp (v - h))) u

theorem measurable_J (h : ℝ) : Measurable (J h) := by
  have hshift : Continuous (fun u : ℝ => u - h) := continuous_id.sub continuous_const
  exact U_exp_continuous.measurable.sub
    (((U_exp_continuous.comp hshift).const_mul (Real.exp h)).measurable.indicator measurableSet_Ioi)

theorem J_add_delay {h v : ℝ} (hv : 0 < v) :
    J h (v + h) = Real.exp h * (Real.exp (-h) * U (Real.exp (v + h)) - U (Real.exp v)) := by
  have hmem : v + h ∈ Ioi h := by simpa only [mem_Ioi, zero_add] using add_lt_add_right hv h
  have hexp : Real.exp h * Real.exp (-h) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [J, indicator_of_mem hmem, add_sub_cancel_right, mul_sub, ← mul_assoc, hexp, one_mul]

theorem J_exp_bound {h M : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hU : ∀ u : ℝ, 0 ≤ u → |U (Real.exp u)| ≤ M * Real.exp (2 * u))
    {u : ℝ} (hu : 0 ≤ u) :
    |J h u| ≤ (M * (1 + Real.exp h)) * Real.exp (2 * u) := by
  by_cases hs : u ∈ Ioi h
  · have hsub : 0 ≤ u - h := sub_nonneg.mpr (show h < u from hs).le
    have hmajor : |U (Real.exp (u - h))| ≤ M * Real.exp (2 * u) :=
      (hU (u - h) hsub).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith)) hM)
    rw [J, indicator_of_mem hs]
    calc
      _ ≤ |U (Real.exp u)| + |Real.exp h * U (Real.exp (u - h))| := abs_sub _ _
      _ ≤ M * Real.exp (2 * u) + Real.exp h * (M * Real.exp (2 * u)) := by
        rw [abs_mul, abs_of_pos (Real.exp_pos h)]
        exact add_le_add (hU u hu) (mul_le_mul_of_nonneg_left hmajor (Real.exp_pos h).le)
      _ = _ := by ring
  · rw [J, indicator_of_notMem hs, sub_zero]
    exact (hU u hu).trans (by
      calc
        M * Real.exp (2 * u) ≤ M * Real.exp (2 * u) +
            Real.exp h * (M * Real.exp (2 * u)) := le_add_of_nonneg_right (by positivity)
        _ = _ := by ring)

def multiplier (h : ℝ) (s : ℂ) : ℂ := 1 - Complex.exp ((1 - s) * (h : ℂ))

/-- The analytic expression using the ordinary transform completed at one. -/
def transform (h : ℝ) (s : ℂ) : ℂ := multiplier h s * CompleteMangoldtAtOne.completed s

theorem transform_eq_mul_laurent (h : ℝ) {s : ℂ} (hs : s ≠ 1) :
    transform h s = multiplier h s * CompleteMangoldtLaurent.transform s := by
  rw [transform, CompleteMangoldtAtOne.completed_disk_cauchy.1.1 s hs]

private theorem differentiable_multiplier (h : ℝ) : Differentiable ℂ (multiplier h) := by
  unfold multiplier
  fun_prop

private theorem translate_Ioi (h : ℝ) (f : ℝ → ℂ) :
    (IntegrableOn (fun u => f (u - h)) (Ioi h) ↔ IntegrableOn f (Ioi 0)) ∧
      (∫ u in Ioi h, f (u - h)) = ∫ v in Ioi (0 : ℝ), f v := by
  have A : MeasurableEmbedding (fun u : ℝ => u + (-h)) :=
    (Homeomorph.addRight (-h)).isClosedEmbedding.measurableEmbedding
  have hpre : (fun u : ℝ => u + (-h)) ⁻¹' Ioi (0 : ℝ) = Ioi h := by
    ext u
    change 0 < u + (-h) ↔ h < u
    rw [← sub_eq_add_neg, sub_pos]
  have hi := A.integrableOn_map_iff (f := f) (μ := volume) (s := Ioi (0 : ℝ))
  have he := A.setIntegral_map (μ := volume) f (Ioi (0 : ℝ))
  rw [MeasureTheory.map_add_right_eq_self, hpre] at hi he
  exact ⟨by simpa only [Function.comp_def, sub_eq_add_neg] using hi.symm,
    by simpa only [sub_eq_add_neg] using he.symm⟩

/-- Absolute convergence and the exact delay multiplier on the initial half-plane. -/
theorem laplace_half_plane {h : ℝ} (hh : 0 ≤ h) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun u : ℝ => Complex.exp (-s * u) * (J h u : ℂ)) (Ioi 0) ∧
      (∫ u : ℝ in Ioi 0, Complex.exp (-s * u) * (J h u : ℂ)) = transform h s := by
  let f (u : ℝ) := Complex.exp (-s * u) * (U (Real.exp u) : ℂ)
  let c := Complex.exp ((1 - s) * (h : ℂ))
  have hf : IntegrableOn f (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), f u) = CompleteMangoldtLaurent.transform s :=
    CompleteMangoldtLaurent.transform_integral_and_zero_germs.1 s hs
  have hdel : IntegrableOn (fun u => c * f (u - h)) (Ioi h) :=
    ((translate_Ioi h f).1.mpr hf.1).const_mul c
  have hcut : IntegrableOn ((Ioi h).indicator (fun u => c * f (u - h))) (Ioi 0) :=
    (hdel.integrable_indicator measurableSet_Ioi).integrableOn
  have hsub : Ioi h ⊆ Ioi (0 : ℝ) := fun _ hu => hh.trans_lt hu
  have hcut_eq : (∫ u in Ioi (0 : ℝ), (Ioi h).indicator (fun v => c * f (v - h)) u) =
      c * ∫ u in Ioi (0 : ℝ), f u := by
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr hsub,
      integral_const_mul, (translate_Ioi h f).2]
  have hweight : (fun u : ℝ => Complex.exp (-s * u) * (J h u : ℂ)) =
      fun u => f u - (Ioi h).indicator (fun v => c * f (v - h)) u := by
    funext u
    by_cases hu : u ∈ Ioi h
    · have hexp : Complex.exp (-s * (u : ℂ)) * Complex.exp (h : ℂ) =
          Complex.exp ((1 - s) * (h : ℂ)) * Complex.exp (-s * ((u : ℂ) - (h : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        ring
      simp only [J, indicator_of_mem hu, f, c, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_exp, mul_sub, ← mul_assoc, hexp]
    · simp only [J, indicator_of_notMem hu, sub_zero, f]
  have hs1 : s ≠ 1 := by
    intro he
    subst s
    norm_num at hs
  rw [hweight]
  refine ⟨hf.1.sub hcut, ?_⟩
  rw [integral_sub hf.1 hcut, hcut_eq, hf.2, transform_eq_mul_laurent h hs1]
  change _ = (1 - c) * CompleteMangoldtLaurent.transform s
  ring

theorem iterated_derivative_moment {h : ℝ} (hh : 0 ≤ h) (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun u : ℝ => (-(u : ℂ)) ^ k *
      (Complex.exp (-s * u) * (J h u : ℂ))) (Ioi 0) ∧
      iteratedDeriv k (transform h) s =
        ∫ u : ℝ in Ioi 0, (-(u : ℂ)) ^ k * (Complex.exp (-s * u) * (J h u : ℂ)) :=
  CompleteMangoldtMoments.iterated_derivative_moment_of_integral
    (Φ := transform h) (σ₀ := 1) (measurable_J h)
    (fun z hz => laplace_half_plane (s := z) hh hz) k hs

theorem analyticAt_transform (h : ℝ) {s : ℂ} (hs : s ≠ 0) (hz : riemannZeta s ≠ 0) :
    AnalyticAt ℂ (transform h) s :=
  ((differentiable_multiplier h).analyticAt s).mul
    (CompleteMangoldtAtOne.completed_disk_cauchy.1.2.2.1 s hs hz)

theorem multiplier_ne_zero {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : s.re < 1) :
    multiplier h s ≠ 0 := by
  have hnorm : 1 < ‖Complex.exp ((1 - s) * (h : ℂ))‖ := by
    rw [Complex.norm_exp]
    have hre : ((1 - s) * (h : ℂ)).re = (1 - s.re) * h := by
      simp [Complex.mul_re, Complex.sub_re]
    rw [hre]
    exact Real.one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr hs) hh)
  intro hz
  have hEq : 1 = Complex.exp ((1 - s) * (h : ℂ)) := sub_eq_zero.mp hz
  rw [← hEq, norm_one] at hnorm
  exact (lt_irrefl _ hnorm)

/-- Every actual zeta zero gives a simple pole with the full multiplicity in the
residue. The real-part inequality is supplied by zeta nonvanishing. -/
theorem transform_zero_germ {h : ℝ} (hh : 0 < h) {ρ : ℂ} (hz : riemannZeta ρ = 0) :
    let c := multiplier h ρ * ((analyticOrderNatAt riemannZeta ρ : ℂ) / (ρ * (1 - ρ)))
    c ≠ 0 ∧ ∃ R : ℂ → ℂ, AnalyticAt ℂ R ρ ∧
      ∀ᶠ s in 𝓝[≠] ρ, transform h s = c / (s - ρ) + R s := by
  dsimp only
  let c := (analyticOrderNatAt riemannZeta ρ : ℂ) / (ρ * (1 - ρ))
  obtain ⟨_, hc, H, hH, hprincipal⟩ :=
    CompleteMangoldtLaurent.transform_integral_and_zero_germs.2 ρ hz
  have hρ : ρ.re < 1 := lt_of_not_ge fun hr => riemannZeta_ne_zero_of_one_le_re hr hz
  have hρ1 : ρ ≠ 1 := by
    intro he
    subst ρ
    norm_num at hρ
  let R (s : ℂ) := c * dslope (multiplier h) ρ s + multiplier h s * H s
  refine ⟨mul_ne_zero (multiplier_ne_zero hh hρ) hc, R, ?_, ?_⟩
  · have hd : DifferentiableOn ℂ (dslope (multiplier h) ρ) univ :=
      (Complex.differentiableOn_dslope (show (univ : Set ℂ) ∈ 𝓝 ρ from univ_mem)).2
        (differentiable_multiplier h).differentiableOn
    exact (analyticAt_const.mul (hd.analyticAt univ_mem)).add
      (((differentiable_multiplier h).analyticAt ρ).mul hH)
  · have hne : ∀ᶠ s in 𝓝 ρ, s ≠ 1 := continuousAt_id.eventually_ne hρ1
    filter_upwards [hprincipal, nhdsWithin_le_nhds hne, self_mem_nhdsWithin] with s hEq hs1 hsρ
    change s ≠ ρ at hsρ
    change CompleteMangoldtLaurent.transform s = c / (s - ρ) + H s at hEq
    rw [transform_eq_mul_laurent h hs1, hEq]
    dsimp only [R]
    rw [dslope_of_ne _ hsρ, slope_def_field]
    ring

end D5.S3.Weil.Mertens.IntegratedExplicit.CompleteMangoldtDelayed
