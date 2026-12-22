/- GID: D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticTwoTailCurvature
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticTwoTailCurvature
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Exact quadratic slope curvature for two interior tails of a continuous positive cap. -/

import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticUniform
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Filter MeasureTheory Set
open CostTransport.JointCappedZeroMoments CostTransport.JointCappedPlateauMoments
open scoped Topology

set_option autoImplicit false

namespace CostTransport.CutoffEnvelope

private theorem localInverseAt {P : ℝ → ℝ} {x p : ℝ}
    (hP : HasStrictDerivAt P p x) (hp : p ≠ 0) :
    ∃ Q : ℝ → ℝ, Q (P x) = x ∧
      (∀ᶠ z in 𝓝 (P x), P (Q z) = z) ∧
      HasStrictDerivAt Q p⁻¹ (P x) := by
  let E := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 p hp)
  have hE : HasStrictFDerivAt P (E : ℝ →L[ℝ] ℝ) x :=
    hP.hasStrictFDerivAt_equiv hp
  refine ⟨hE.localInverse P E x, hE.localInverse_apply_image,
    hE.eventually_right_inverse, ?_⟩
  simpa [E, ContinuousLinearEquiv.unitsEquivAut_apply_symm] using
    hE.to_localInverse.hasStrictDerivAt

private theorem movingTails {P : ℝ → ℝ} {L R dL dR b : ℝ}
    (hL : HasStrictDerivAt P dL L) (hR : HasStrictDerivAt P dR R)
    (hpL : 0 ≤ dL) (hpR : 0 < dR) (hb : b = -(L + R)) :
    ∃ left right : ℝ → ℝ, left b = L ∧ right b = R ∧
      (∀ᶠ z in 𝓝 b, left z + right z = -z ∧ P (right z) - P (left z) = P R - P L) ∧
      HasStrictDerivAt left (-dR / (dL + dR)) b ∧
      HasStrictDerivAt right (-dL / (dL + dR)) b := by
  obtain ⟨Q, hQbase, hQinv, hQ⟩ := localInverseAt hR hpR.ne'
  let delta := P R - P L
  let shift : ℝ → ℝ := fun x => P x + delta
  have hshiftBase : shift L = P R := by dsimp [shift, delta]; ring
  have hshift : HasStrictDerivAt shift dL L := hL.add_const delta
  let y : ℝ → ℝ := Q ∘ shift
  have hyBase : y L = R := by simpa [y, hshiftBase] using hQbase
  have hy : HasStrictDerivAt y (dR⁻¹ * dL) L :=
    hQ.comp_of_eq L hshift hshiftBase.symm
  have hyInv : ∀ᶠ x in 𝓝 L, P (y x) = shift x := by
    have hto : Tendsto shift (𝓝 L) (𝓝 (P R)) := by
      rw [← hshiftBase]
      exact hshift.hasDerivAt.continuousAt
    exact hto.eventually hQinv
  let slope : ℝ → ℝ := fun x => -(x + y x)
  have hSlope : HasStrictDerivAt slope (-(1 + dR⁻¹ * dL)) L :=
    ((hasStrictDerivAt_id L).add hy).neg
  have hSlopeBase : slope L = b := by simp [slope, hyBase, hb]
  have hSlopeNe : -(1 + dR⁻¹ * dL) ≠ 0 :=
    neg_ne_zero.mpr (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (inv_nonneg.mpr hpR.le) hpL)))
  obtain ⟨left, hleftBase, hleftInv, hleft⟩ := localInverseAt hSlope hSlopeNe
  rw [hSlopeBase] at hleftBase hleftInv hleft
  have hleft' : HasStrictDerivAt left (-dR / (dL + dR)) b := by
    convert hleft using 1
    field_simp [hpR.ne', ne_of_gt (add_pos_of_nonneg_of_pos hpL hpR)]
    ring
  let right : ℝ → ℝ := y ∘ left
  have hrightBase : right b = R := by simp [right, hleftBase, hyBase]
  refine ⟨left, right, hleftBase, hrightBase, ?_, hleft', ?_⟩
  · have hto : Tendsto left (𝓝 b) (𝓝 L) := hleftBase ▸ hleft.hasDerivAt.continuousAt
    filter_upwards [hleftInv, hto.eventually hyInv] with z hz hm
    change -(left z + right z) = z at hz
    change P (right z) = P (left z) + delta at hm
    constructor <;> linarith
  · have h := hy.comp_of_eq b hleft' hleftBase.symm
    convert h using 1
    field_simp [hpR.ne', ne_of_gt (add_pos_of_nonneg_of_pos hpL hpR)]

-- The moving tail moment only inverts the primitive at the upper cutoff.
theorem movingTailMomentNonneg {f : ℝ → ℝ} (hf : Continuous f) {L R b B : ℝ}
    (hL : 0 ≤ f L) (hR : 0 < f R) (hb : b = -(L + R)) :
    ∃ left right : ℝ → ℝ, left b = L ∧ right b = R ∧
      ContinuousAt left b ∧ ContinuousAt right b ∧
      (∀ᶠ z in 𝓝 b, left z + right z = -z ∧
        (∫ t in (0 : ℝ)..right z, f t) - (∫ t in (0 : ℝ)..left z, f t) =
        (∫ t in (0 : ℝ)..R, f t) - (∫ t in (0 : ℝ)..L, f t)) ∧
      HasDerivAt
        (fun z => B * z / 2 + (∫ t in (-1 : ℝ)..left z, t * f t) +
          (∫ t in right z..(1 : ℝ), t * f t))
        (B / 2 + (R - L) * f L * f R / (f L + f R)) b := by
  let P : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, f t
  have hPL : HasStrictDerivAt P (f L) L := hf.integral_hasStrictDerivAt 0 L
  have hPR : HasStrictDerivAt P (f R) R := hf.integral_hasStrictDerivAt 0 R
  obtain ⟨left, right, hl, hr, hmass, hleft, hright⟩ := movingTails hPL hPR hL hR hb
  refine ⟨left, right, hl, hr, hleft.hasDerivAt.continuousAt,
    hright.hasDerivAt.continuousAt, hmass, ?_⟩
  have hc : Continuous (fun x : ℝ => x * f x) := continuous_id.mul hf
  have hml := hc.integral_hasStrictDerivAt (-1) L
  have hmr := intervalIntegral.integral_hasStrictDerivAt_left
    (hc.intervalIntegrable R 1) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hlMoment := (hml.comp_of_eq b hleft hl.symm).hasDerivAt
  have hrMoment := (hmr.comp_of_eq b hright hr.symm).hasDerivAt
  have hlinear : HasDerivAt (fun z : ℝ => B * z / 2) (B / 2) b := by
    simpa using ((hasDerivAt_id b).const_mul B).div_const 2
  convert (hlinear.add hlMoment).add hrMoment using 1
  · rfl
  · field_simp [ne_of_gt (add_pos_of_nonneg_of_pos hL hR)]
    ring


theorem movingTailMoment {f : ℝ → ℝ} (hf : Continuous f) {L R b B : ℝ}
    (hL : 0 < f L) (hR : 0 < f R) (hb : b = -(L + R)) :
    ∃ left right : ℝ → ℝ, left b = L ∧ right b = R ∧
      ContinuousAt left b ∧ ContinuousAt right b ∧
      (∀ᶠ z in 𝓝 b, left z + right z = -z ∧
        (∫ t in (0 : ℝ)..right z, f t) - (∫ t in (0 : ℝ)..left z, f t) =
        (∫ t in (0 : ℝ)..R, f t) - (∫ t in (0 : ℝ)..L, f t)) ∧
      HasDerivAt
        (fun z => B * z / 2 + (∫ t in (-1 : ℝ)..left z, t * f t) +
          (∫ t in right z..(1 : ℝ), t * f t))
        (B / 2 + (R - L) * f L * f R / (f L + f R)) b := by
  exact movingTailMomentNonneg hf hL.le hR hb

theorem derivativeAtFullStrictCutoff {K : Set ℝ} (hK : IsCompact K)
    {F : ℝ → ℝ} (hF : ContinuousOn F K) {C : FiniteMeasure ℝ}
    (suppC : ∀ᵐ x ∂(C : Measure ℝ), x ∈ K) {B b top τ : ℝ}
    (htop : top ∈ K) (hmax : IsMaxOn (fun t => F t - b * t) K top)
    (hunique : ∀ x ∈ contactSet K F b top, x = top) (hτ : 0 < τ)
    (hmass : (C : Measure ℝ).real {x | τ < gap F b top x} = B) :
    HasDerivAt (envelope K F C B)
      ((∫ x in {x | τ < gap F b top x}, x ∂(C : Measure ℝ)) - B * top) b := by
  have hclosed : B ≤ (C : Measure ℝ).real {x | τ ≤ gap F b top x} := by
    rw [← hmass]
    apply measureReal_mono
    · intro x hx
      exact show τ ≤ gap F b top x from (show τ < gap F b top x from hx).le
    · exact measure_ne_top _ _
  obtain ⟨l, u, lo, hi, hl, hu, hlohi, hplateau, hleft, hright⟩ :=
    qualifying_cutoff_derivatives hK hF suppC htop hmax hτ.le hmass.le (Or.inr hclosed)
  let plateau : Measure ℝ := (C : Measure ℝ).restrict {x | gap F b top x = τ}
  have hmplateau : AttainableIntegral plateau id 0 = Icc lo hi := by
    simpa [plateau, hτ.ne', measureReal_restrict_apply_univ, hmass] using hplateau
  have heqzero := attainable_integral_zero plateau id
  obtain ⟨hlo, hhi⟩ := (Icc_eq_Icc_iff hlohi).mp (hmplateau.symm.trans heqzero)
  have hla := hunique l hl.1
  have hua := hunique u hu.1
  apply hasDerivAt_iff_tendsto_slope_left_right.mpr
  constructor
  · apply (hasDerivWithinAt_iff_tendsto_slope' (by simp : b ∉ Iio b)).mp
    simpa [hτ.ne', hlo, hua] using hleft
  · apply (hasDerivWithinAt_iff_tendsto_slope' (by simp : b ∉ Ioi b)).mp
    simpa [hτ.ne', hhi, hla] using hright

theorem derivativeAtTwoTails {C : FiniteMeasure ℝ}
    (suppC : ∀ᵐ x ∂(C : Measure ℝ), x ∈ Icc (-1 : ℝ) 1) {B b L R : ℝ}
    (hL : -1 < L) (hLR : L < R) (hR : R < 1) (hCenter : L + R = -b)
    (hMass : (C : Measure ℝ).real (Ico (-1) L ∪ Ioc R 1) = B) :
    HasDerivAt (envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) C B)
      ((∫ x in Ico (-1) L ∪ Ioc R 1, x ∂(C : Measure ℝ)) + B * b / 2) b := by
  let K := Icc (-1 : ℝ) 1
  let F : ℝ → ℝ := fun t => -t^2
  let top := -b / 2
  let r := (R - L) / 2
  let τ := r^2
  have htop : top ∈ K := ⟨by dsimp [top]; linarith, by dsimp [top]; linarith⟩
  have hgap (x : ℝ) : gap F b top x = (x+b/2)^2 := by
    dsimp [gap, F, top]
    ring
  have hmax : IsMaxOn (fun t => F t - b * t) K top := by
    intro x hx
    change F x - b*x ≤ F top-b*top
    exact sub_nonneg.mp (by rw [← gap, hgap]; exact sq_nonneg _)
  have hcontact (x : ℝ) (hx : x ∈ contactSet K F b top) : x = top := by
    have h := hx.2
    rw [hgap] at h
    dsimp [top]
    have hzero : x + b / 2 = 0 := by
      by_contra hn
      exact (ne_of_gt (sq_pos_of_ne_zero hn)) h
    linarith
  have hr : 0 < r := by dsimp [r]; linarith
  have hS : {x | τ < gap F b top x} =ᵐ[(C : Measure ℝ)] Ico (-1) L ∪ Ioc R 1 := by
    filter_upwards [suppC] with x hx
    simp only [Set.mem_union, Set.mem_Ico, Set.mem_Ioc]
    apply propext
    have hl : -b / 2 - r = L := by dsimp [r]; linarith
    have hright : -b / 2 + r = R := by dsimp [r]; linarith
    change (r^2 < gap F b top x) ↔ (-1 ≤ x ∧ x < L) ∨ (R < x ∧ x ≤ 1)
    rw [hgap, twoTails hr.le, hl, hright]
    simp [hx.1, hx.2]
  have hm : (C : Measure ℝ).real {x | τ < gap F b top x} = B :=
    (measureReal_congr hS).trans hMass
  have hd := derivativeAtFullStrictCutoff isCompact_Icc
    (show ContinuousOn F K from (show Continuous F by dsimp [F]; fun_prop).continuousOn)
    suppC htop hmax hcontact (pow_pos hr _) hm
  rw [setIntegral_congr_set hS] at hd
  convert hd using 1
  dsimp [top]
  ring

noncomputable def densityCap {f : ℝ → ℝ} (hf : Continuous f) : FiniteMeasure ℝ :=
  ⟨(volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (f x)),
    isFiniteMeasure_withDensity_ofReal hf.integrableOn_Icc.hasFiniteIntegral⟩

theorem densityCap_supp {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ᵐ x ∂(densityCap hf : Measure ℝ), x ∈ Icc (-1 : ℝ) 1 := by
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem measurableSet_Icc)

private theorem densityCap_integral {f g : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ f x)
    {S : Set ℝ} (hS : MeasurableSet S) (hSK : S ⊆ Icc (-1 : ℝ) 1) :
    (∫ x in S, g x ∂(densityCap hf : Measure ℝ)) = ∫ x in S, f x * g x := by
  change (∫ x in S, g x ∂((volume.restrict (Icc (-1 : ℝ) 1)).withDensity
    (fun x => ENNReal.ofReal (f x)))) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
        hf.measurable.ennreal_ofReal (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) g hS,
    Measure.restrict_restrict_of_subset hSK]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hS] with x hx
  rw [ENNReal.toReal_ofReal (hn x (hSK hx)), smul_eq_mul]

private theorem integral_tails {g : ℝ → ℝ} (hg : Continuous g)
    {L R : ℝ} (hL : -1 ≤ L) (hLR : L ≤ R) (hR : R ≤ 1) :
    (∫ x in Ico (-1) L ∪ Ioc R 1, g x) =
      (∫ x in (-1 : ℝ)..L, g x) + ∫ x in R..(1 : ℝ), g x := by
  have hd : Disjoint (Ico (-1) L) (Ioc R 1) := by
    refine Set.disjoint_left.mpr ?_
    intro t ht ht'
    exact lt_irrefl t (ht.2.trans (hLR.trans_lt ht'.1))
  rw [setIntegral_union hd measurableSet_Ioc
    (hg.integrableOn_Icc.mono_set Ico_subset_Icc_self)
    (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
    integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le hR]

theorem tail_readouts {f : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ f x)
    {L R : ℝ} (hL : -1 ≤ L) (hLR : L ≤ R) (hR : R ≤ 1) :
    let C := (densityCap hf : Measure ℝ)
    let S := Ico (-1) L ∪ Ioc R 1
    C.real S = (∫ x in (-1 : ℝ)..L, f x) + (∫ x in R..(1 : ℝ), f x) ∧
      (∫ x in S, x ∂C) = (∫ x in (-1 : ℝ)..L, x*f x) + (∫ x in R..(1 : ℝ), x*f x) := by
  let S := Ico (-1) L ∪ Ioc R 1
  have hSK : S ⊆ Icc (-1 : ℝ) 1 := by
    rintro x (hx | hx)
    · exact ⟨hx.1, hx.2.le.trans (hLR.trans hR)⟩
    · exact ⟨hL.trans (hLR.trans hx.1.le), hx.2⟩
  have hS : MeasurableSet S := measurableSet_Ico.union measurableSet_Ioc
  constructor
  · have h := densityCap_integral (g := fun _ => 1) hf hn hS hSK
    rw [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at h
    simp only [mul_one] at h
    exact h.trans (integral_tails hf hL hLR hR)
  · have h := densityCap_integral (g := id) hf hn hS hSK
    simp only [id_eq, mul_comm (a := f _)] at h
    exact h.trans (integral_tails (continuous_id.mul hf) hL hLR hR)

theorem tailMass_sub_primitive {f : ℝ → ℝ} (hf : Continuous f) (L R : ℝ) :
    (∫ x in (-1 : ℝ)..L, f x) + (∫ x in R..(1 : ℝ), f x) =
      ((∫ x in (0 : ℝ)..(1 : ℝ), f x) - (∫ x in (0 : ℝ)..(-1 : ℝ), f x)) -
      ((∫ x in (0 : ℝ)..R, f x) - (∫ x in (0 : ℝ)..L, f x)) := by
  have hL := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 (-1)) (hf.intervalIntegrable (-1) L)
  have hR := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 R) (hf.intervalIntegrable R 1)
  linarith

-- Only the upper cutoff needs positive density for the local two-tail curvature.
theorem interiorCurvatureNonneg {f : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) {B b L R : ℝ}
    (hL : -1 < L) (hLR : L < R) (hR : R < 1) (hposR : 0 < f R) (hcenter : L + R = -b)
    (hB : ((densityCap hf : FiniteMeasure ℝ) : Measure ℝ).real (Ico (-1) L ∪ Ioc R 1) = B) :
    ∃ left right : ℝ → ℝ, left b = L ∧ right b = R ∧
      ContinuousAt left b ∧ ContinuousAt right b ∧
      (∀ᶠ z in 𝓝 b, -1 < left z ∧ left z < right z ∧ right z < 1 ∧
        left z + right z = -z ∧
        ((densityCap hf : FiniteMeasure ℝ) : Measure ℝ).real
          (Ico (-1) (left z) ∪ Ioc (right z) 1) = B) ∧
      HasDerivAt (deriv (envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) (densityCap hf) B))
        (B / 2 + (R - L) * f L * f R / (f L + f R)) b := by
  have hb : b = -(L+R) := by linarith
  obtain ⟨left, right, hl, hr, hcl, hcr, heqs, hmoment⟩ :=
    movingTailMomentNonneg (B := B) hf (hn L) hposR hb
  have hn' (x) (_ : x ∈ Icc (-1 : ℝ) 1) := hn x
  have hReadout := (tail_readouts hf hn' hL.le hLR.le hR.le).1
  have hInL : ∀ᶠ z in 𝓝 b, -1 < left z := hcl (Ioi_mem_nhds (hl ▸ hL))
  have hInR : ∀ᶠ z in 𝓝 b, right z < 1 := hcr (Iio_mem_nhds (hr ▸ hR))
  have hInLR : ∀ᶠ z in 𝓝 b, left z < right z := by
    have hs := hcr.sub hcl
    have hp : 0 < (fun z => right z - left z) b := by simp [hl, hr, sub_pos.mpr hLR]
    have hev : ∀ᶠ z in 𝓝 b, 0 < right z - left z := hs (Ioi_mem_nhds hp)
    exact hev.mono fun z hz => sub_pos.mp hz
  have hlocal : ∀ᶠ z in 𝓝 b, -1 < left z ∧ left z < right z ∧ right z < 1 ∧
      left z + right z = -z ∧
      (densityCap hf : Measure ℝ).real (Ico (-1) (left z) ∪ Ioc (right z) 1) = B := by
    filter_upwards [hInL, hInLR, hInR, heqs] with z hzL hzLR hzR hEq
    refine ⟨hzL, hzLR, hzR, hEq.1, ?_⟩
    rw [(tail_readouts hf hn' hzL.le hzLR.le hzR.le).1, tailMass_sub_primitive hf,
      hEq.2, ← tailMass_sub_primitive hf L R, ← hReadout, hB]
  refine ⟨left, right, hl, hr, hcl, hcr, hlocal, hmoment.congr_of_eventuallyEq ?_⟩
  filter_upwards [hlocal] with z hz
  have d := (derivativeAtTwoTails (densityCap_supp hf) hz.1 hz.2.1 hz.2.2.1
    hz.2.2.2.1 hz.2.2.2.2).deriv
  rw [(tail_readouts hf hn' hz.1.le hz.2.1.le hz.2.2.1.le).2] at d
  rw [d]
  ring

/-- With two distinct interior cutoff points under a positive continuous density, the
two tails persist locally and the quadratic slope envelope has the stated second derivative. -/
theorem quadratic_two_tail_curvature {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (hpos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < f x)
    {C : FiniteMeasure ℝ}
    (hC : (C : Measure ℝ) = (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
      (fun x => ENNReal.ofReal (f x)))
    {B b L R : ℝ} (hL : -1 < L) (hLR : L < R) (hR : R < 1) (hcenter : L + R = -b)
    (hB : (C : Measure ℝ).real (Ico (-1) L ∪ Ioc R 1) = B) :
    ∃ left right : ℝ → ℝ, left b = L ∧ right b = R ∧
      (∀ᶠ z in 𝓝 b, -1 < left z ∧ left z < right z ∧ right z < 1 ∧
        left z + right z = -z ∧ (C : Measure ℝ).real (Ico (-1) (left z) ∪ Ioc (right z) 1) = B) ∧
      HasDerivAt (deriv (envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) C B))
        (B / 2 + (R - L) * f L * f R / (f L + f R)) b := by
  let clamp : ℝ → ℝ := fun x => max (-1) (min x 1)
  have hclamp : ∀ x, clamp x ∈ Icc (-1 : ℝ) 1 := by
    intro x
    dsimp [clamp]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have heq : ∀ x ∈ Icc (-1 : ℝ) 1, clamp x = x := by
    intro x hx
    simp [clamp, min_eq_left hx.2, max_eq_right hx.1]
  let g : ℝ → ℝ := f ∘ clamp
  have hg : Continuous g := hf.comp_continuous (by dsimp [clamp]; fun_prop) hclamp
  have hgp (x : ℝ) : 0 < g x := hpos (clamp x) (hclamp x)
  have hgl : g L = f L := congrArg f (heq L ⟨hL.le, hLR.le.trans hR.le⟩)
  have hgr : g R = f R := congrArg f (heq R ⟨hL.le.trans hLR.le, hR.le⟩)
  have hcap : C = densityCap hg := by
    apply FiniteMeasure.toMeasure_injective
    rw [hC]
    change (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (f x)) =
      (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (g x))
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    simp [g, heq x hx]
  subst C
  obtain ⟨left, right, hl, hr, _, _, hlocal, hd⟩ :=
    interiorCurvatureNonneg hg (fun x => (hgp x).le)
      hL hLR hR (hgp R) hcenter hB
  exact ⟨left, right, hl, hr, hlocal, by simpa only [hgl, hgr] using hd⟩

end CostTransport.CutoffEnvelope
