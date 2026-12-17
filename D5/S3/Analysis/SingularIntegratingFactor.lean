/- GID: D5/S3/Analysis/SingularIntegratingFactor
   generality: G
   mirror-B: D5/B/S3/Analysis/SingularIntegratingFactor
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A divergent integrating factor gives zero downstream flux and exact branch mass. -/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Omega original.

A positive increasing integrating factor may diverge at the downstream endpoint.
The normalized upstream integral still gives a continuous zero-endpoint flux
and its dissipation accounts for the entire integrated source.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set MeasureTheory
open scoped Topology

namespace D5.S3.Analysis.SingularIntegratingFactor

/-- Finite endpoints, constant source, integrating factor and damping coefficient. -/
structure Branch where
  a : ℝ
  b : ℝ
  source : ℝ
  weight : ℝ → ℝ
  rate : ℝ → ℝ

/-- The normalized primitive in the open interval, extended by zero. -/
noncomputable def flux (p : Branch) (x : ℝ) : ℝ :=
  if x ∈ Ioo p.a p.b then p.source * (∫ y in p.a..x, p.weight y) / p.weight x else 0

private theorem integrable_piece (p : Branch) (hm : Measurable p.weight)
    (hp : ∀ x ∈ Ioo p.a p.b, 0 < p.weight x) (hmono : MonotoneOn p.weight (Ioo p.a p.b))
    {s x : ℝ} (hs : p.a ≤ s) (hx : x ∈ Ioo p.a p.b) (hsx : s ≤ x) :
    IntervalIntegrable p.weight volume s x := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hsx]
  refine Integrable.mono' (g := fun _ => p.weight x) (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo s x))]
    with y hy
  have hy' : y ∈ Ioo p.a p.b := ⟨hs.trans_lt hy.1, hy.2.trans hx.2⟩
  rw [Real.norm_of_nonneg (hp y hy').le]
  exact hmono hy' hx hy.2.le

private theorem piece_bounds (p : Branch) (hm : Measurable p.weight)
    (hp : ∀ x ∈ Ioo p.a p.b, 0 < p.weight x) (hmono : MonotoneOn p.weight (Ioo p.a p.b))
    {s x : ℝ} (hs : p.a ≤ s) (hx : x ∈ Ioo p.a p.b) (hsx : s ≤ x) :
    0 ≤ (∫ y in s..x, p.weight y) ∧ (∫ y in s..x, p.weight y) ≤ (x - s) * p.weight x := by
  have hi := integrable_piece p hm hp hmono hs hx hsx
  have hmemb (y : ℝ) (hy : y ∈ Ioo s x) : y ∈ Ioo p.a p.b :=
    ⟨hs.trans_lt hy.1, hy.2.trans hx.2⟩
  constructor
  · simpa only [intervalIntegral.integral_zero] using
      (intervalIntegral.integral_mono_on_of_le_Ioo hsx
        (intervalIntegrable_const (c := (0 : ℝ))) hi
        (fun y hy => (hp y (hmemb y hy)).le))
  · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      (intervalIntegral.integral_mono_on_of_le_Ioo hsx hi
        (intervalIntegrable_const (c := p.weight x))
        (fun y hy => hmono (hmemb y hy) hx hy.2.le))

private theorem flux_bounds (p : Branch) (hL : 0 ≤ p.source) (hm : Measurable p.weight)
    (hp : ∀ x ∈ Ioo p.a p.b, 0 < p.weight x) (hmono : MonotoneOn p.weight (Ioo p.a p.b))
    {x : ℝ} (hx : x ∈ Ioo p.a p.b) : 0 ≤ flux p x ∧ flux p x ≤ p.source * (x - p.a) := by
  have hb := piece_bounds p hm hp hmono le_rfl hx hx.1.le
  rw [flux, ite_eq_left hx]
  exact ⟨div_nonneg (mul_nonneg hL hb.1) (hp x hx).le,
    (div_le_iff₀ (hp x hx)).mpr (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb.2 hL)⟩

private theorem downstream_limit (p : Branch) (hab : p.a < p.b) (hL : 0 ≤ p.source)
    (hm : Measurable p.weight) (hp : ∀ x ∈ Ioo p.a p.b, 0 < p.weight x)
    (hmono : MonotoneOn p.weight (Ioo p.a p.b))
    (hinf : Tendsto p.weight (𝓝[<] p.b) atTop) :
    ContinuousAt (flux p) p.b := by
  have hf : flux p p.b = 0 := by simp [flux]
  rw [Metric.continuousAt_iff, hf]
  intro ε hε
  let gap := min ((p.b - p.a) / 2) (ε / (4 * (p.source + 1)))
  have hgap : 0 < gap := lt_min (by linarith) (by positivity)
  let u := p.b - gap
  have hu : u ∈ Ioo p.a p.b := by
    have hg : gap ≤ (p.b - p.a) / 2 := min_le_left _ _
    exact ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have hlate : p.source * (p.b - u) < ε / 2 := by
    have hg : gap ≤ ε / (4 * (p.source + 1)) := min_le_right _ _
    have hprod := (le_div_iff₀ (show 0 < 4 * (p.source + 1) by positivity)).mp hg
    dsimp [u]
    nlinarith [mul_nonneg hgap.le hL]
  let early := p.source * ∫ y in p.a..u, p.weight y
  have hlarge : ∀ᶠ x in 𝓝[<] p.b, 2 * early / ε < p.weight x :=
    hinf.eventually (eventually_gt_atTop _)
  rw [eventually_nhdsWithin_iff] at hlarge
  have hu' : ∀ᶠ x in 𝓝 p.b, u < x := Ioi_mem_nhds hu.2
  have hevent : ∀ᶠ x in 𝓝 p.b, u < x ∧ (x < p.b → 2 * early / ε < p.weight x) :=
    hu'.and hlarge
  obtain ⟨d, hd, hnear⟩ := Metric.eventually_nhds_iff.mp hevent
  refine ⟨d, hd, fun x hx => ?_⟩
  by_cases hx' : x ∈ Ioo p.a p.b
  · have ⟨hux, hw⟩ := hnear hx
    have hearly : early / p.weight x < ε / 2 := by
      have hprod := (div_lt_iff₀ hε).mp (hw hx'.2)
      apply (div_lt_iff₀ (hp x hx')).mpr
      nlinarith
    have htail := (piece_bounds p hm hp hmono hu.1.le hx' hux.le).2
    have htail' : p.source * (∫ y in u..x, p.weight y) / p.weight x ≤ p.source * (x - u) :=
      (div_le_iff₀ (hp x hx')).mpr (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left htail hL)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (integrable_piece p hm hp hmono le_rfl hu hu.1.le)
      (integrable_piece p hm hp hmono hu.1.le hx' hux.le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (flux_bounds p hL hm hp hmono hx').1,
      flux, ite_eq_left hx', ← hsplit, mul_add, add_div]
    change early / p.weight x + _ < ε
    have hsmall := mul_le_mul_of_nonneg_left (sub_le_sub_right hx'.2.le u) hL
    linarith
  · simpa [flux, hx'] using hε

private theorem flux_derivative (p : Branch) (hm : Measurable p.weight)
    (hp : ∀ x ∈ Ioo p.a p.b, 0 < p.weight x) (hmono : MonotoneOn p.weight (Ioo p.a p.b))
    (hd : ∀ x ∈ Ioo p.a p.b, HasDerivAt p.weight (p.rate x * p.weight x) x)
    {x : ℝ} (hx : x ∈ Ioo p.a p.b) :
    HasDerivAt (flux p) (p.source - p.rate x * flux p x) x := by
  have hweight := hd x hx
  have hraw := ((intervalIntegral.integral_hasDerivAt_right
      (integrable_piece p hm hp hmono le_rfl hx hx.1.le)
      hm.stronglyMeasurable.stronglyMeasurableAtFilter hweight.continuousAt).const_mul
      p.source).div hweight (hp x hx).ne'
  have hloc : flux p =ᶠ[𝓝 x] (fun u => p.source * (∫ y in p.a..u, p.weight y) / p.weight u) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact ite_eq_left hy
  convert hraw.congr_of_eventuallyEq hloc using 1
  rw [flux, ite_eq_left hx]
  field_simp [(hp x hx).ne']

/-- The canonical nonnegative branch flux has zero endpoint traces and exact integrated loss. -/
theorem branch_flux_mass (p : Branch) :
    let observe := flux p
    p.a < p.b → 0 ≤ p.source → Measurable p.weight →
    (∀ x ∈ Ioo p.a p.b, 0 < p.weight x) → MonotoneOn p.weight (Ioo p.a p.b) →
    (∀ x ∈ Ioo p.a p.b, HasDerivAt p.weight (p.rate x * p.weight x) x) →
    (∀ x ∈ Ioo p.a p.b, 0 ≤ p.rate x) → Tendsto p.weight (𝓝[<] p.b) atTop →
    ContinuousOn observe (Icc p.a p.b) ∧ observe p.a = 0 ∧ observe p.b = 0 ∧
    (∀ x ∈ Ioo p.a p.b, 0 ≤ observe x ∧ observe x ≤ p.source * (x - p.a)) ∧
    (∀ x ∈ Ioo p.a p.b, HasDerivAt observe (p.source - p.rate x * observe x) x) ∧
    IntegrableOn (fun x => p.rate x * observe x) (Ioo p.a p.b) ∧
    (∫ x in Ioo p.a p.b, p.rate x * observe x) = p.source * (p.b - p.a) := by
  intro observe hab hL hm hp hmono hd hc hinf
  have ha : observe p.a = 0 := by simp [observe, flux]
  have hb : observe p.b = 0 := by simp [observe, flux]
  have hbounds (x : ℝ) (hx : x ∈ Ioo p.a p.b) : 0 ≤ observe x ∧ observe x ≤ p.source * (x - p.a) :=
    flux_bounds p hL hm hp hmono hx
  have hderiv (x : ℝ) (hx : x ∈ Ioo p.a p.b) :
      HasDerivAt observe (p.source - p.rate x * observe x) x :=
    flux_derivative p hm hp hmono hd hx
  have hca : ContinuousAt observe p.a := by
    rw [Metric.continuousAt_iff, ha]
    intro ε hε
    refine ⟨ε / (p.source + 1), by positivity, fun x hx => ?_⟩
    by_cases hx' : x ∈ Ioo p.a p.b
    · have h := hbounds x hx'
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx'.1.le)] at hx
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h.1]
      have ht := (lt_div_iff₀ (show 0 < p.source + 1 by positivity)).mp hx
      nlinarith [h.2]
    · simpa [observe, flux, hx'] using hε
  have hcb : ContinuousAt observe p.b := downstream_limit p hab hL hm hp hmono hinf
  have hcont : ContinuousOn observe (Icc p.a p.b) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hax
    · exact hca.continuousWithinAt
    rcases hx.2.eq_or_lt with rfl | hxb
    · exact hcb.continuousWithinAt
    exact (hderiv x ⟨hax, hxb⟩).continuousAt.continuousWithinAt
  let primitive := fun x => p.source * x - observe x
  have hprim : ContinuousOn primitive (Icc p.a p.b) :=
    ((continuous_const.mul continuous_id).continuousOn).sub hcont
  have hpd (x : ℝ) (hx : x ∈ Ioo p.a p.b) :
      HasDerivAt primitive (p.rate x * observe x) x := by
    have hlin : HasDerivAt (fun y : ℝ => p.source * y) p.source x := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul p.source
    have h := hlin.sub (hderiv x hx)
    change HasDerivAt primitive (p.source - (p.source - p.rate x * observe x)) x at h
    convert h using 1; ring
  have hioc := intervalIntegral.integrableOn_deriv_of_nonneg hprim hpd
    (fun x hx => mul_nonneg (hc x hx) (hbounds x hx).1)
  refine ⟨hcont, ha, hb, hbounds, hderiv, hioc.mono_set Ioo_subset_Ioc_self, ?_⟩
  have hmass := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hprim hpd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hioc)
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at hmass
  rw [hmass]
  dsimp [primitive]
  rw [ha, hb]
  ring

end D5.S3.Analysis.SingularIntegratingFactor
