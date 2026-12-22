/- GID: D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffBoundary
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffBoundary
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: One-sided curvature when the lower removal tail reaches the carrier endpoint. -/

import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticTwoTailCurvature
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.ProjIcc

open Filter MeasureTheory Set
open CostTransport.JointCappedZeroMoments CostTransport.JointCappedPlateauMoments
open scoped Topology NNReal ENNReal ContDiff

set_option autoImplicit false

namespace CostTransport.CutoffEnvelope

private theorem interiorSecondContinuous {f : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) {B b L R : ℝ}
    (hL : -1 < L) (hLR : L < R) (hR : R < 1) (hposR : 0 < f R)
    (hcenter : L + R = -b)
    (hB : (densityCap hf : Measure ℝ).real (Ico (-1) L ∪ Ioc R 1) = B) :
    let H := envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) (densityCap hf) B
    HasDerivAt (deriv H) (B / 2 + (R - L) * f L * f R / (f L + f R)) b ∧
      ContinuousAt (deriv (deriv H)) b := by
  obtain ⟨l, u, hl, hu, hcl, hcu, hlocal, hbase⟩ :=
    interiorCurvatureNonneg hf hn hL hLR hR hposR hcenter hB
  refine ⟨hbase, ?_⟩
  let readout : ℝ → ℝ := fun z => B / 2 +
    (u z - l z) * f (l z) * f (u z) / (f (l z) + f (u z))
  have hp : ContinuousAt (fun z => f (l z)) b :=
    hf.continuousAt.comp hcl
  have hq : ContinuousAt (fun z => f (u z)) b :=
    hf.continuousAt.comp hcu
  have hden : f (l b) + f (u b) ≠ 0 :=
    ne_of_gt (by rw [hl, hu]; exact add_pos_of_nonneg_of_pos (hn L) hposR)
  have hReadout : ContinuousAt readout b :=
    continuousAt_const.add ((((hcu.sub hcl).mul hp).mul hq).div (hp.add hq) hden)
  apply hReadout.congr_of_eventuallyEq
  have hpos : ∀ᶠ z in 𝓝 b, 0 < f (u z) :=
    hq (by change Ioi 0 ∈ 𝓝 (f (u b)); rw [hu]; exact Ioi_mem_nhds hposR)
  filter_upwards [hlocal, hpos] with z hz hzp
  obtain ⟨_, _, _, _, _, _, _, hd⟩ :=
    interiorCurvatureNonneg hf hn hz.1 hz.2.1 hz.2.2.1 hzp hz.2.2.2.1 hz.2.2.2.2
  exact hd.deriv

private theorem locallyContDiffTwo {H : ℝ → ℝ} {b : ℝ}
    (h : ∀ᶠ z in 𝓝 b, DifferentiableAt ℝ H z ∧ DifferentiableAt ℝ (deriv H) z ∧
      ContinuousAt (deriv (deriv H)) z) : ContDiffAt ℝ 2 H b := by
  obtain ⟨s, hsub, hs, hb⟩ := mem_nhds_iff.mp h
  have hn : ContDiffOn ℝ 2 H s := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨fun z hz => (hsub hz).1.differentiableWithinAt, by simp, ?_⟩
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    exact ⟨fun z hz => (hsub hz).2.1.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr fun z hz => (hsub hz).2.2.continuousWithinAt⟩
  exact hn.contDiffAt (hs.mem_nhds hb)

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


private theorem boundaryCurvatureNonneg {f : ℝ → ℝ} (hf : Continuous f)
    (hNonneg : ∀ x, 0 ≤ f x)
    {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (hrPos : 0 < f r) :
    let b := 1 - r
    let C := densityCap hf
    let B := (C : Measure ℝ).real (Ioc r 1)
    let H := envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) C B
    (∀ᶠ z in 𝓝 b, DifferentiableAt ℝ H z ∧ ContinuousAt (deriv H) z) ∧
      HasDerivAt H ((∫ x in Ioc r 1, x ∂(C : Measure ℝ)) + B * b / 2) b ∧
      HasDerivWithinAt (deriv H)
        (B / 2 + (r + 1) * f (-1) * f r / (f (-1) + f r)) (Iio b) b ∧
      HasDerivWithinAt (deriv H) (B / 2) (Ioi b) b ∧
      (ContDiffAt ℝ 2 H b ↔ f (-1) = 0) ∧
      (f (-1) = 0 → HasDerivAt (deriv H) (B / 2) b) := by
  let b : ℝ := 1 - r
  let C := densityCap hf
  let B := (C : Measure ℝ).real (Ioc r 1)
  let H := envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) C B
  change (∀ᶠ z in 𝓝 b, DifferentiableAt ℝ H z ∧ ContinuousAt (deriv H) z) ∧
    HasDerivAt H ((∫ x in Ioc r 1, x ∂(C : Measure ℝ)) + B * b / 2) b ∧
    HasDerivWithinAt (deriv H)
      (B / 2 + (r + 1) * f (-1) * f r / (f (-1) + f r)) (Iio b) b ∧
    HasDerivWithinAt (deriv H) (B / 2) (Ioi b) b ∧
    (ContDiffAt ℝ 2 H b ↔ f (-1) = 0) ∧
    (f (-1) = 0 → HasDerivAt (deriv H) (B / 2) b)
  have hL := hNonneg (-1)
  have hn (x) (_ : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ f x := hNonneg x
  have hb : b = -((-1 : ℝ) + r) := by dsimp [b]; ring
  have hb2 : b < 2 := by dsimp [b]; linarith [hr.1]
  obtain ⟨l, u, hl, hu, hcl, hcu, heqs, hmoment⟩ :=
    movingTailMomentNonneg (B := B) hf hL hrPos hb
  let P : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, f t
  have hP (x : ℝ) : HasDerivAt P (f x) x :=
    (hf.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hprimitive : Monotone P :=
    monotone_of_deriv_nonneg (fun x => (hP x).differentiableAt)
      (fun x => (hP x).deriv.symm ▸ hNonneg x)
  have hposNear : {x : ℝ | 0 < f x} ∈ 𝓝 r := hf.continuousAt (Ioi_mem_nhds hrPos)
  obtain ⟨a, c, hrac, hac⟩ := mem_nhds_iff_exists_Ioo_subset.mp hposNear
  have hstrict : StrictMonoOn P (Ioo a c) :=
    strictMonoOn_of_deriv_pos (convex_Ioo a c)
      (fun x _ => (hP x).continuousAt.continuousWithinAt) (fun x hx => by
        rw [(hP x).deriv, interior_Ioo] at *
        exact hac hx)
  have huac : ∀ᶠ z in 𝓝 b, u z ∈ Ioo a c := hcu (by rw [hu]; exact Ioo_mem_nhds hrac.1 hrac.2)
  have huPos : ∀ᶠ z in 𝓝 b, 0 < f (u z) := huac.mono fun _ hz => hac hz
  have hLinside : ∀ᶠ z in 𝓝[Iio b] b, -1 < l z := by
    filter_upwards [heqs.filter_mono nhdsWithin_le_nhds,
      huac.filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin (a := b) (s := Iio b)] with z hzEq hzu hz
    by_contra! hzL
    have hmass : P (u z) - P (l z) = P r - P (-1) := hzEq.2
    have hzU : u z ≤ r :=
      (hstrict.le_iff_le hzu hrac).mp (by linarith only [hmass, hprimitive hzL])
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
  have hLeftLocal : ∀ᶠ z in 𝓝[Iio b] b,
      DifferentiableAt ℝ H z ∧ ContinuousAt (deriv H) z := by
    filter_upwards [hLeft, huPos.filter_mono nhdsWithin_le_nhds] with z hz hFz
    obtain ⟨hzL, hzLR, hzU, hzc, hzm⟩ := hz
    obtain ⟨_, _, _, _, _, _, _, hdz⟩ :=
      interiorCurvatureNonneg hf hNonneg hzL hzLR hzU hFz hzc hzm
    exact ⟨(derivativeAtTwoTails (densityCap_supp hf) hzL hzLR hzU hzc hzm).differentiableAt,
      hdz.continuousAt⟩
  have hLocal : ∀ᶠ z in 𝓝 b, DifferentiableAt ℝ H z ∧ ContinuousAt (deriv H) z := by
    filter_upwards [eventually_nhdsWithin_iff.mp hLeftLocal, Iio_mem_nhds hb2] with z hz hz2
    rcases lt_trichotomy z b with h | rfl | h
    · exact hz h
    · exact ⟨hpoint.differentiableAt, hcPoint⟩
    · refine ⟨(hupper z h.le hz2).differentiableAt,
        (hfirstRight z).continuousAt.congr_of_eventuallyEq ?_⟩
      filter_upwards [Ioi_mem_nhds h, Iio_mem_nhds hz2] with w hw hw2
      exact (hupper w (le_of_lt (show b < w from hw)) hw2).deriv
  have commonSecond (hz : f (-1) = 0) : HasDerivAt (deriv H) (B / 2) b := by
    have hl' : HasDerivWithinAt (deriv H) (B / 2) (Iio b) b := by
      simpa [hz] using hdLeft
    have he := hl'.Iic_of_Iio.union hdRight.Ici_of_Ioi
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at he
    exact he
  refine ⟨hLocal, hpoint, hdLeft, hdRight, ⟨?_, ?_⟩, commonSecond⟩
  · intro hc
    have hd : DifferentiableAt ℝ (deriv H) b :=
      (hc.derivWithin (m := 1) (le_refl _)).differentiableAt (by norm_num)
    have hEqL := (hdLeft.derivWithin (uniqueDiffWithinAt_Iio b)).symm.trans
      (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio b))
    have hEqR := (hdRight.derivWithin (uniqueDiffWithinAt_Ioi b)).symm.trans
      (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi b))
    by_contra he
    have hposL : 0 < f (-1) := lt_of_le_of_ne hL (Ne.symm he)
    have hrone : 0 < r + 1 := by linarith [hr.1]
    have hp : 0 < (r + 1) * f (-1) * f r / (f (-1) + f r) :=
      div_pos (mul_pos (mul_pos hrone hposL) hrPos) (add_pos hposL hrPos)
    linarith only [hEqL, hEqR, hp]
  · intro hzero
    let q : ℝ → ℝ := fun z =>
      B / 2 + (u z - l z) * f (l z) * f (u z) / (f (l z) + f (u z))
    have hQ : ContinuousAt q b := by
      have hfl : ContinuousAt (fun z => f (l z)) b := hf.continuousAt.comp hcl
      have hfu : ContinuousAt (fun z => f (u z)) b := hf.continuousAt.comp hcu
      have hden : f (l b) + f (u b) ≠ 0 := by simpa [hl, hu, hzero] using hrPos.ne'
      exact continuousAt_const.add ((((hcu.sub hcl).mul hfl).mul hfu).div
        (hfl.add hfu) hden)
    have hQb : q b = B / 2 := by simp [q, hl, hu, hzero]
    have hLeftSecond : ∀ᶠ z in 𝓝[Iio b] b,
        HasDerivAt (deriv H) (q z) z ∧ ContinuousAt (deriv (deriv H)) z := by
      filter_upwards [hLeft, huPos.filter_mono nhdsWithin_le_nhds] with z hz hzp
      exact interiorSecondContinuous hf hNonneg hz.1 hz.2.1 hz.2.2.1 hzp
        hz.2.2.2.1 hz.2.2.2.2
    have hRightAt (z : ℝ) (hz : b < z) (hz2 : z < 2) :
        HasDerivAt (deriv H) (B / 2) z := by
      apply (hfirstRight z).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hz, Iio_mem_nhds hz2] with w hw hw2
      exact (hupper w (le_of_lt (show b < w from hw)) hw2).deriv
    have hRightContinuous (z : ℝ) (hz : b < z) (hz2 : z < 2) :
        ContinuousAt (deriv (deriv H)) z := by
      apply (continuousAt_const (y := B / 2)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hz, Iio_mem_nhds hz2] with w hw hw2
      exact (hRightAt w hw hw2).deriv
    have hAt := commonSecond hzero
    have hAtCont : ContinuousAt (deriv (deriv H)) b := by
      apply continuousAt_iff_continuous_left'_right'.mpr
      constructor
      · exact hQ.continuousWithinAt.congr_of_eventuallyEq
          (hLeftSecond.mono fun _ hz => hz.1.deriv) (hAt.deriv.trans hQb.symm)
      · apply (continuousAt_const (y := B / 2)).continuousWithinAt.congr_of_eventuallyEq _ hAt.deriv
        filter_upwards [(show ∀ᶠ z : ℝ in 𝓝 b, z < 2 from Iio_mem_nhds hb2).filter_mono nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin (a := b) (s := Ioi b)] with w hw2 hw
        exact (hRightAt w hw hw2).deriv
    apply locallyContDiffTwo
    filter_upwards [hLocal, eventually_nhdsWithin_iff.mp hLeftSecond, Iio_mem_nhds hb2]
      with z hz hleft hz2
    refine ⟨hz.1, ?_⟩
    rcases lt_trichotomy z b with h | rfl | h
    · exact ⟨(hleft h).1.differentiableAt, (hleft h).2⟩
    · exact ⟨hAt.differentiableAt, hAtCont⟩
    · exact ⟨(hRightAt z h hz2).differentiableAt, hRightContinuous z h hz2⟩


/-- At the loss of the lower removal tail, the quadratic envelope is locally twice
continuously differentiable exactly when the lower endpoint density vanishes.
The upper cutoff is interior and has positive density. -/
theorem quadratic_cutoff_boundary_nonnegative {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ f x)
    {C : FiniteMeasure ℝ}
    (hC : (C : Measure ℝ) = (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
      (fun x => ENNReal.ofReal (f x)))
    {r B : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (hfr : 0 < f r)
    (hB : (C : Measure ℝ).real (Ioc r 1) = B) :
    let b := 1 - r
    let H := envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) C B
    (∀ᶠ z in 𝓝 b, DifferentiableAt ℝ H z ∧ ContinuousAt (deriv H) z) ∧
      HasDerivAt H ((∫ x in Ioc r 1, x ∂(C : Measure ℝ)) + B * b / 2) b ∧
      HasDerivWithinAt (deriv H)
        (B / 2 + (r + 1) * f (-1) * f r / (f (-1) + f r)) (Iio b) b ∧
      HasDerivWithinAt (deriv H) (B / 2) (Ioi b) b ∧
      (ContDiffAt ℝ 2 H b ↔ f (-1) = 0) ∧
      (f (-1) = 0 → HasDerivAt (deriv H) (B / 2) b) := by
  subst B
  let project : ℝ → Icc (-1 : ℝ) 1 := projIcc (-1) 1 (by norm_num)
  let g : ℝ → ℝ := fun x => f (project x)
  have hg : Continuous g :=
    (continuousOn_iff_continuous_domRestrict.mp hf).comp continuous_projIcc
  have hgn (x : ℝ) : 0 ≤ g x := hn (project x) (project x).property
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
  have hgrPos : 0 < g r := by simpa only [hgr] using hfr
  obtain ⟨hloc, hpoint, hleft, hright, hc₂, hsecond⟩ :=
    boundaryCurvatureNonneg hg hgn hr hgrPos
  exact ⟨hloc, hpoint, by simpa only [hgl, hgr] using hleft, hright,
    by simpa only [hgl] using hc₂, by simpa only [hgl] using hsecond⟩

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
  have hL : 0 < f (-1) := hpos (-1) ⟨le_rfl, by norm_num⟩
  have hR : 0 < f r := hpos r ⟨hr.1.le, hr.2.le⟩
  obtain ⟨hlocal, hfirst, hleft, hright, _, _⟩ :=
    quadratic_cutoff_boundary_nonnegative hf (fun x hx => (hpos x hx).le) hC hr hR hB
  have hrOne : 0 < r + 1 := by linarith [hr.1]
  exact ⟨hlocal, hfirst, hleft, hright,
    lt_add_of_pos_right _ (div_pos (mul_pos (mul_pos hrOne hL) hR) (add_pos hL hR))⟩

end CostTransport.CutoffEnvelope
