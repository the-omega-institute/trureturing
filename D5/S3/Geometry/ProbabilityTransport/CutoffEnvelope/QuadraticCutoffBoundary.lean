/- GID: D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffBoundary
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffBoundary
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: One-sided curvature when the lower removal tail reaches the carrier endpoint. -/

import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticTwoTailCurvature
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.ProjIcc

open Filter MeasureTheory Set
open CostTransport.JointCappedZeroMoments CostTransport.JointCappedPlateauMoments
open scoped Topology NNReal ENNReal

set_option autoImplicit false

namespace CostTransport.CutoffEnvelope

private theorem derivativeAtUpperTail {C : FiniteMeasure ℝ}
    (suppC : ∀ᵐ x ∂(C : Measure ℝ), x ∈ Icc (-1 : ℝ) 1) {b r B : ℝ}
    (hr : r ∈ Ioo (-1 : ℝ) 1) (hbr : 1 - r ≤ b) (hb : b < 2)
    (hB : (C : Measure ℝ).real (Ioc r 1) = B) :
    HasDerivAt (envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) C B)
      ((∫ x in Ioc r 1, x ∂(C : Measure ℝ)) + B * b / 2) b := by
  let K := Icc (-1 : ℝ) 1
  let F : ℝ → ℝ := fun t => -t^2
  let top := -b / 2
  let radius := r + b / 2
  have hr₁ := hr.1
  have hr₂ := hr.2
  have htop : top ∈ K := ⟨by dsimp [top]; linarith, by dsimp [top]; linarith⟩
  have hgap (x : ℝ) : gap F b top x = (x + b / 2)^2 := by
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
  have hrad : 0 < radius := by dsimp [radius]; linarith
  have hS : {x | radius^2 < gap F b top x} =ᵐ[(C : Measure ℝ)] Ioc r 1 := by
    filter_upwards [suppC] with x hx
    apply propext
    change (radius^2 < gap F b top x) ↔ (r < x ∧ x ≤ 1)
    have hleft : -b / 2 - radius ≤ -1 := by dsimp [radius]; linarith
    have hright : -b / 2 + radius = r := by dsimp [radius]; ring
    rw [hgap, twoTails hrad.le, hright]
    simp [hx.2, not_lt.mpr (hleft.trans hx.1)]
  have hm : (C : Measure ℝ).real {x | radius^2 < gap F b top x} = B :=
    (measureReal_congr hS).trans hB
  have hd := derivativeAtFullStrictCutoff isCompact_Icc
    (show ContinuousOn F K from (show Continuous F by dsimp [F]; fun_prop).continuousOn)
    suppC htop hmax hcontact (pow_pos hrad _) hm
  rw [setIntegral_congr_set hS] at hd
  convert hd using 1
  dsimp [top]
  ring


private theorem quadratic_cutoff_boundary_continuous {f : ℝ → ℝ} (hf : Continuous f)
    (hpos : ∀ x, 0 < f x)
    {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    let b := 1 - r
    let C := densityCap hf
    let B := (C : Measure ℝ).real (Ioc r 1)
    let H := envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) C B
    (∀ᶠ z in 𝓝 b, DifferentiableAt ℝ H z ∧ ContinuousAt (deriv H) z) ∧
      HasDerivAt H ((∫ x in Ioc r 1, x ∂(C : Measure ℝ)) + B * b / 2) b ∧
      HasDerivWithinAt (deriv H)
        (B / 2 + (r + 1) * f (-1) * f r / (f (-1) + f r)) (Iio b) b ∧
      HasDerivWithinAt (deriv H) (B / 2) (Ioi b) b := by
  let b : ℝ := 1 - r
  let C := densityCap hf
  let B := (C : Measure ℝ).real (Ioc r 1)
  let H := envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) C B
  change (∀ᶠ z in 𝓝 b, DifferentiableAt ℝ H z ∧ ContinuousAt (deriv H) z) ∧
    HasDerivAt H ((∫ x in Ioc r 1, x ∂(C : Measure ℝ)) + B * b / 2) b ∧
    HasDerivWithinAt (deriv H)
      (B / 2 + (r + 1) * f (-1) * f r / (f (-1) + f r)) (Iio b) b ∧
    HasDerivWithinAt (deriv H) (B / 2) (Ioi b) b
  have hL := hpos (-1)
  have hR := hpos r
  have hn (x) (_ : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ f x := (hpos x).le
  have hb : b = -((-1 : ℝ) + r) := by dsimp [b]; ring
  have hb2 : b < 2 := by dsimp [b]; linarith [hr.1]
  obtain ⟨l, u, hl, hu, hcl, hcu, heqs, hmoment⟩ :=
    movingTailMoment (B := B) hf hL hR hb
  have hprimitive : StrictMono (fun x : ℝ => ∫ t in (0 : ℝ)..x, f t) :=
    strictMono_of_deriv_pos fun x => by
      rw [(hf.integral_hasStrictDerivAt 0 x).hasDerivAt.deriv]
      exact hpos x
  have hLinside : ∀ᶠ z in 𝓝[Iio b] b, -1 < l z := by
    filter_upwards [heqs.filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin (a := b) (s := Iio b)] with z hzEq hz
    by_contra! hzL
    have hzU : u z ≤ r :=
      hprimitive.le_iff_le.mp (by linarith only [hzEq.2, hprimitive.monotone hzL])
    have hz' : z < b := hz
    linarith only [hzEq.1, hzL, hzU, hz', hb]
  have hLR : ∀ᶠ z in 𝓝 b, l z < u z := by
    have hd := hcu.sub hcl
    have hbase : 0 < (fun z => u z - l z) b := by
      simpa only [hu, hl, sub_pos] using hr.1
    have hev : ∀ᶠ z in 𝓝 b, 0 < u z - l z := hd (Ioi_mem_nhds hbase)
    exact hev.mono fun _ hz => sub_pos.mp hz
  have hUinside : ∀ᶠ z in 𝓝 b, u z < 1 := hcu (Iio_mem_nhds (hu ▸ hr.2))
  have hbaseReadout := tail_readouts hf hn (le_refl (-1 : ℝ)) hr.1.le hr.2.le
  have hbaseMass : B = (∫ x in (-1 : ℝ)..(-1 : ℝ), f x) + ∫ x in r..(1 : ℝ), f x := by
    simpa [B, C] using hbaseReadout.1
  have hbaseMoment :
      (∫ x in Ioc r 1, x ∂(C : Measure ℝ)) = ∫ x in r..(1 : ℝ), x * f x := by
    simpa [C] using hbaseReadout.2
  have hLeft : ∀ᶠ z in 𝓝[Iio b] b, -1 < l z ∧ l z < u z ∧ u z < 1 ∧
      l z + u z = -z ∧ (C : Measure ℝ).real (Ico (-1) (l z) ∪ Ioc (u z) 1) = B := by
    filter_upwards [hLinside, hLR.filter_mono nhdsWithin_le_nhds,
      hUinside.filter_mono nhdsWithin_le_nhds, heqs.filter_mono nhdsWithin_le_nhds]
      with z hzL hzLR hzU hzEq
    refine ⟨hzL, hzLR, hzU, hzEq.1, ?_⟩
    change (densityCap hf : Measure ℝ).real (Ico (-1) (l z) ∪ Ioc (u z) 1) = B
    rw [(tail_readouts hf hn hzL.le hzLR.le hzU.le).1, tailMass_sub_primitive hf,
      hzEq.2, ← tailMass_sub_primitive hf (-1) r, hbaseMass]
  let firstLeft : ℝ → ℝ := fun z => B * z / 2 +
    (∫ t in (-1 : ℝ)..l z, t * f t) + (∫ t in u z..(1 : ℝ), t * f t)
  let firstRight : ℝ → ℝ := fun z => (∫ x in Ioc r 1, x ∂(C : Measure ℝ)) + B * z / 2
  have hupper (z : ℝ) (hz : b ≤ z) (hz2 : z < 2) :
      HasDerivAt H (firstRight z) z :=
    derivativeAtUpperTail (densityCap_supp hf) hr hz hz2 rfl
  have hpoint := hupper b le_rfl hb2
  have hpointR : deriv H b = firstRight b := hpoint.deriv
  have hpointL : deriv H b = firstLeft b := by
    rw [hpointR]
    dsimp [firstRight, firstLeft]
    rw [hl, hu, intervalIntegral.integral_same, add_zero, hbaseMoment]
    ring
  have hLeftEq : deriv H =ᶠ[𝓝[Iio b] b] firstLeft := by
    filter_upwards [hLeft] with z hz
    obtain ⟨hzL, hzLR, hzU, hzc, hzm⟩ := hz
    have hd := (derivativeAtTwoTails (densityCap_supp hf) hzL hzLR hzU hzc hzm).deriv
    change deriv H z = firstLeft z
    change deriv H z = _ at hd
    rw [(tail_readouts hf hn hzL.le hzLR.le hzU.le).2] at hd
    rw [hd]
    dsimp [firstLeft]
    ring
  have hRightEq : deriv H =ᶠ[𝓝[Ioi b] b] firstRight := by
    have hnear : ∀ᶠ z : ℝ in 𝓝 b, z < 2 := Iio_mem_nhds hb2
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin (a := b) (s := Ioi b)] with z hz2 hz
    exact (hupper z (le_of_lt (show b < z from hz)) hz2).deriv
  have hfirstLeft : HasDerivAt firstLeft
      (B / 2 + (r + 1) * f (-1) * f r / (f (-1) + f r)) b :=
    by simpa only [firstLeft, sub_neg_eq_add, add_comm r 1] using hmoment
  have hfirstRight (z : ℝ) : HasDerivAt firstRight (B / 2) z := by
    simpa [firstRight] using
      (((hasDerivAt_id z).const_mul B).div_const 2).const_add
        (∫ x in Ioc r 1, x ∂(C : Measure ℝ))
  have hdLeft := hfirstLeft.hasDerivWithinAt.congr_of_eventuallyEq hLeftEq hpointL
  have hdRight := (hfirstRight b).hasDerivWithinAt.congr_of_eventuallyEq hRightEq hpointR
  have hcPoint : ContinuousAt (deriv H) b :=
    continuousAt_iff_continuous_left'_right'.mpr ⟨hdLeft.continuousWithinAt, hdRight.continuousWithinAt⟩
  refine ⟨?_, hpoint, hdLeft, hdRight⟩
  have hLeftLocal : ∀ᶠ z in 𝓝[Iio b] b,
      DifferentiableAt ℝ H z ∧ ContinuousAt (deriv H) z := by
    filter_upwards [hLeft] with z hz
    obtain ⟨hzL, hzLR, hzU, hzc, hzm⟩ := hz
    obtain ⟨_, _, _, _, _, hdz⟩ :=
      quadratic_two_tail_curvature (C := densityCap hf) hf.continuousOn
        (fun x _ => hpos x) rfl hzL hzLR hzU hzc hzm
    exact ⟨(derivativeAtTwoTails (densityCap_supp hf) hzL hzLR hzU hzc hzm).differentiableAt,
      hdz.continuousAt⟩
  filter_upwards [eventually_nhdsWithin_iff.mp hLeftLocal, Iio_mem_nhds hb2] with z hz hz2
  rcases lt_trichotomy z b with h | rfl | h
  · exact hz h
  · exact ⟨hpoint.differentiableAt, hcPoint⟩
  · refine ⟨(hupper z h.le hz2).differentiableAt,
      (hfirstRight z).continuousAt.congr_of_eventuallyEq ?_⟩
    filter_upwards [Ioi_mem_nhds h, Iio_mem_nhds hz2] with w hw hw2
    exact (hupper w (le_of_lt (show b < w from hw)) hw2).deriv


/-- The fixed-budget quadratic envelope is locally continuously differentiable
at the loss of the lower tail, with distinct one-sided curvatures. -/
theorem quadratic_cutoff_boundary {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hpos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < f x)
    {C : FiniteMeasure ℝ}
    (hC : (C : Measure ℝ) = (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
      (fun x => ENNReal.ofReal (f x)))
    {r B : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1)
    (hB : (C : Measure ℝ).real (Ioc r 1) = B) :
    let b := 1 - r
    let H := envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) C B
    (∀ᶠ z in 𝓝 b, DifferentiableAt ℝ H z ∧ ContinuousAt (deriv H) z) ∧
      HasDerivAt H ((∫ x in Ioc r 1, x ∂(C : Measure ℝ)) + B * b / 2) b ∧
      HasDerivWithinAt (deriv H)
        (B / 2 + (r + 1) * f (-1) * f r / (f (-1) + f r)) (Iio b) b ∧
      HasDerivWithinAt (deriv H) (B / 2) (Ioi b) b ∧
      B / 2 < B / 2 + (r + 1) * f (-1) * f r / (f (-1) + f r) := by
  subst B
  let project : ℝ → Icc (-1 : ℝ) 1 := projIcc (-1) 1 (by norm_num)
  let g : ℝ → ℝ := fun x => f (project x)
  have hg : Continuous g :=
    (continuousOn_iff_continuous_restrict.mp hf).comp continuous_projIcc
  have hgp (x : ℝ) : 0 < g x := hpos (project x) (project x).property
  have heq (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : g x = f x := by
    simp [g, project, projIcc_of_mem _ hx]
  have hLmem : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hRmem : r ∈ Icc (-1 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
  have hgl := heq (-1) hLmem
  have hgr := heq r hRmem
  have hcap : C = densityCap hg := by
    apply FiniteMeasure.toMeasure_injective
    rw [hC]
    change (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (f x)) =
      (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (g x))
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    simp [heq x hx]
  subst C
  obtain ⟨hloc, hpoint, hleft, hright⟩ := quadratic_cutoff_boundary_continuous hg hgp hr
  have hpL := hpos (-1) hLmem
  have hpR := hpos r hRmem
  have hrOne : 0 < r + 1 := by linarith [hr.1]
  refine ⟨hloc, hpoint, ?_, hright, ?_⟩
  · simpa only [hgl, hgr] using hleft
  · exact lt_add_of_pos_right _ (div_pos (mul_pos (mul_pos hrOne hpL) hpR) (add_pos hpL hpR))

end CostTransport.CutoffEnvelope
