/- GID: D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffSmoothness
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffSmoothness
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Characterize local second-order smoothness at the quadratic removal cutoff boundary. -/

import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffBoundary

open Filter MeasureTheory Set
open Asymptotics CostTransport.JointCappedZeroMoments
open scoped Topology ContDiff ENNReal

set_option autoImplicit false

namespace CostTransport.CutoffEnvelope

private theorem pairedCutoffDisplacement {P : ℝ → ℝ}
    (continuousP : Continuous P) (monotoneP : Monotone P)
    (left right displacement : ℝ) :
    ∃ nextLeft nextRight : ℝ,
      nextLeft + nextRight = left + right + displacement ∧
      P nextRight - P nextLeft = P right - P left ∧
      nextLeft - left ∈ Icc (min 0 displacement) (max 0 displacement) ∧
      nextRight - right ∈ Icc (min 0 displacement) (max 0 displacement) := by
  let centeredMass : ℝ → ℝ := fun shift =>
    P (right + displacement - shift) - P (left + shift)
  have hcontinuous : Continuous centeredMass := by
    exact (continuousP.comp ((continuous_const.add continuous_const).sub continuous_id)).sub
      (continuousP.comp (continuous_const.add continuous_id))
  have hzero : centeredMass 0 = P (right + displacement) - P left := by simp [centeredMass]
  have hfull : centeredMass displacement = P right - P (left + displacement) := by
    simp [centeredMass]
  suffices hshift : ∃ shift ∈ Icc (min 0 displacement) (max 0 displacement),
      centeredMass shift = P right - P left by
    obtain ⟨shift, hshift, hmass⟩ := hshift
    refine ⟨left + shift, right + displacement - shift, by ring, hmass, ?_, ?_⟩
    · simpa using hshift
    · constructor <;> rcases le_total (0 : ℝ) displacement with hd | hd <;>
        simp_all only [min_eq_left, max_eq_right, min_eq_right, max_eq_left] <;>
        linarith [hshift.1, hshift.2]
  rcases le_total (0 : ℝ) displacement with hd | hd
  · rw [min_eq_left hd, max_eq_right hd]
    exact intermediate_value_Icc' hd hcontinuous.continuousOn
      ⟨by rw [hfull]; exact sub_le_sub_left (monotoneP (by linarith)) _,
        by rw [hzero]; exact sub_le_sub_right (monotoneP (by linarith)) _⟩
  · rw [min_eq_right hd, max_eq_left hd]
    exact intermediate_value_Icc' hd hcontinuous.continuousOn
      ⟨by rw [hzero]; exact sub_le_sub_right (monotoneP (by linarith)) _,
        by rw [hfull]; exact sub_le_sub_left (monotoneP (by linarith)) _⟩

private theorem pairedMomentDerivative {P Q left right : ℝ → ℝ} {slope : ℝ}
    {s leftSide rightSide : Set ℝ} {a d : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d)
    (leftTends : Tendsto left (𝓝[s] slope) (𝓝[leftSide] (left slope)))
    (rightTends : Tendsto right (𝓝[s] slope) (𝓝[rightSide] (right slope)))
    (leftControl : ∀ᶠ z in 𝓝[s] slope, |left z - left slope| ≤ |z - slope|)
    (rightControl : ∀ᶠ z in 𝓝[s] slope, |right z - right slope| ≤ |z - slope|)
    (sumShift : ∀ᶠ z in 𝓝[s] slope, left z - left slope + (right z - right slope) = z - slope)
    (massEq : ∀ᶠ z in 𝓝[s] slope, P (left z) - P (left slope) = P (right z) - P (right slope))
    (leftMass : HasDerivWithinAt P a leftSide (left slope))
    (rightMass : HasDerivWithinAt P d rightSide (right slope))
    (leftMoment : HasDerivWithinAt Q (left slope * a) leftSide (left slope))
    (rightMoment : HasDerivWithinAt Q (right slope * d) rightSide (right slope)) :
    HasDerivWithinAt (fun z => Q (left z) - Q (right z))
      ((left slope - right slope) * (a * d / (a + d))) s slope := by
  let step : ℝ → ℝ := fun z => z - slope
  let leftShift : ℝ → ℝ := fun z => left z - left slope
  let rightShift : ℝ → ℝ := fun z => right z - right slope
  let mass : ℝ → ℝ := fun z => P (left z) - P (left slope)
  let transfer := a * d / (a + d)
  have leftBound : leftShift =O[𝓝[s] slope] step := by
    apply IsBigO.of_bound'
    simpa [leftShift, step, Real.norm_eq_abs] using leftControl
  have rightBound : rightShift =O[𝓝[s] slope] step := by
    apply IsBigO.of_bound'
    simpa [rightShift, step, Real.norm_eq_abs] using rightControl
  have leftMassError : (fun z => mass z - a * leftShift z) =o[𝓝[s] slope] step := by
    apply (((leftMass.isLittleO.comp_tendsto leftTends).trans_isBigO leftBound)).congr_left
    intro z
    simp [mass, leftShift, smul_eq_mul, mul_comm]
  have rightMassError : (fun z => mass z - d * rightShift z) =o[𝓝[s] slope] step := by
    apply ((rightMass.isLittleO.comp_tendsto rightTends).trans_isBigO rightBound).congr'
    · filter_upwards [massEq] with z hz
      simp [mass, rightShift, hz, smul_eq_mul, mul_comm]
    · rfl
  have transferError : (fun z => mass z - transfer * step z) =o[𝓝[s] slope] step := by
    by_cases hsum : a + d = 0
    · have hleft : a = 0 := by linarith
      simpa [transfer, hleft] using leftMassError
    · have weighted := (leftMassError.const_mul_left d).add (rightMassError.const_mul_left a)
      apply (weighted.const_mul_left (a + d)⁻¹).congr'
      · filter_upwards [sumShift] with z hz
        change leftShift z + rightShift z = step z at hz
        dsimp [transfer]
        rw [div_eq_mul_inv, ← hz]
        field_simp
        ring
      · rfl
  have leftMomentError :
      (fun z => Q (left z) - Q (left slope) - left slope * mass z) =o[𝓝[s] slope] step := by
    apply (((leftMoment.isLittleO.comp_tendsto leftTends).trans_isBigO leftBound).sub
      (leftMassError.const_mul_left (left slope))).congr_left
    intro z
    simp only [Function.comp_apply, smul_eq_mul, mass, leftShift]
    ring
  have rightMomentError :
      (fun z => Q (right z) - Q (right slope) - right slope * mass z) =o[𝓝[s] slope] step := by
    apply (((rightMoment.isLittleO.comp_tendsto rightTends).trans_isBigO rightBound).sub
      (rightMassError.const_mul_left (right slope))).congr_left
    intro z
    simp only [Function.comp_apply, smul_eq_mul, mass, rightShift]
    ring
  apply HasDerivWithinAt.of_isLittleO
  apply ((leftMomentError.sub rightMomentError).add
    (transferError.const_mul_left (left slope - right slope))).congr_left
  intro z
  simp only [smul_eq_mul, mass, step, transfer]
  ring

private theorem derivativeAtClippedTails {f : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ f x) {B b L R : ℝ}
    (hR : R ∈ Ioo (-1 : ℝ) 1) (hLR : L < R) (hb : b ∈ Ioo (-2 : ℝ) 2)
    (hcenter : L + R = -b)
    (hm : (∫ x in (-1 : ℝ)..max (-1) L, f x) + (∫ x in R..(1 : ℝ), f x) = B) :
    HasDerivAt (envelope (Icc (-1 : ℝ) 1) (fun x => -x^2) (densityCap hf) B)
      ((∫ x in (-1 : ℝ)..max (-1) L, x * f x) +
        (∫ x in R..(1 : ℝ), x * f x) + B * b / 2) b := by
  let top := -b / 2
  let radius := (R - L) / 2
  let F : ℝ → ℝ := fun x => -x^2
  let C := densityCap hf
  let K := Icc (-1 : ℝ) 1
  let S := Ico (-1) (max (-1) L) ∪ Ioc R 1
  have htop : top ∈ K :=
    ⟨by dsimp [top]; linarith [hb.2], by dsimp [top]; linarith [hb.1]⟩
  have hgap (x : ℝ) : gap F b top x = (x + b / 2)^2 := by
    dsimp [gap, F, top]
    ring
  have hmax : IsMaxOn (fun x => F x - b * x) K top := by
    intro x hx
    change F x - b * x ≤ F top - b * top
    exact sub_nonneg.mp (by rw [← gap, hgap]; exact sq_nonneg _)
  have hcontact : ∀ x ∈ contactSet K F b top, x = top := by
    intro x hx
    have h := hx.2
    rw [hgap] at h
    have hzero : x + b / 2 = 0 := by
      by_contra hne
      exact (ne_of_gt (sq_pos_of_ne_zero hne)) h
    dsimp [top]
    linarith
  have hrad : 0 < radius := by dsimp [radius]; linarith
  have hleft : -b / 2 - radius = L := by dsimp [radius]; linarith
  have hright : -b / 2 + radius = R := by dsimp [radius]; linarith
  have hset : {x | radius^2 < gap F b top x} =ᵐ[(C : Measure ℝ)] S := by
    filter_upwards [densityCap_supp hf] with x hx
    have hleftClip : x < max (-1) L ↔ x < L := by
      rw [lt_max_iff]
      simp [not_lt.mpr hx.1]
    apply propext
    change (radius^2 < gap F b top x) ↔
      (-1 ≤ x ∧ x < max (-1) L) ∨ (R < x ∧ x ≤ 1)
    rw [hgap, twoTails hrad.le, hleft, hright, hleftClip]
    simp [hx.1, hx.2]
  have readouts := tail_readouts hf hn (le_max_left (-1) L)
    (max_le hR.1.le hLR.le) hR.2.le
  have hmass : (C : Measure ℝ).real {x | radius^2 < gap F b top x} = B :=
    ((measureReal_congr hset).trans readouts.1).trans hm
  have slope := derivativeAtFullStrictCutoff isCompact_Icc
    (show ContinuousOn F K from (show Continuous F by dsimp [F]; fun_prop).continuousOn)
    (densityCap_supp hf) htop hmax hcontact (pow_pos hrad _) hmass
  rw [setIntegral_congr_set hset, readouts.2] at slope
  convert slope using 1
  dsimp [top]
  ring

private theorem derivativeClippedFromRight {P : ℝ → ℝ} {c x a : ℝ} (hP : HasDerivAt P a x) :
    HasDerivWithinAt (fun y => P (max c y)) (if x < c then 0 else a) (Ici x) x := by
  by_cases hx : x < c
  · rw [ite_eq_left hx]
    apply (hasDerivWithinAt_const x (Ici x) (P c)).congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx)] with y hy
    rw [max_eq_left (le_of_lt hy)]
  · rw [ite_eq_right hx]
    apply hP.hasDerivWithinAt.congr_of_mem _ self_mem_Ici
    intro y hy
    rw [max_eq_right ((le_of_not_gt hx).trans hy)]

private theorem derivativeClippedFromLeft {P : ℝ → ℝ} {c x a : ℝ} (hP : HasDerivAt P a x) :
    HasDerivWithinAt (fun y => P (max c y)) (if x ≤ c then 0 else a) (Iic x) x := by
  by_cases hx : x ≤ c
  · rw [ite_eq_left hx]
    apply (hasDerivWithinAt_const x (Iic x) (P c)).congr_of_mem _ self_mem_Iic
    intro y hy
    rw [max_eq_left (hy.trans hx)]
  · rw [ite_eq_right hx]
    apply hP.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Iic
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_not_ge hx))] with y hy
    rw [max_eq_right (le_of_lt hy)]

private theorem continuousAtOfControlledDisplacement {p : ℝ → ℝ} {s c : ℝ}
    (bound : ∀ z, |p z - c| ≤ |z - s|) : p s = c ∧ ContinuousAt p s := by
  have hAt : p s = c := by
    simpa [sub_eq_zero] using bound s
  refine ⟨hAt, ?_⟩
  change Tendsto p (𝓝 s) (𝓝 (p s))
  rw [hAt, tendsto_iff_norm_sub_tendsto_zero]
  have hstep : Tendsto (fun z : ℝ => |z - s|) (𝓝 s) (𝓝 0) := by
    have h : ContinuousAt (fun z : ℝ => |z - s|) s :=
      (continuous_id.sub continuous_const).abs.continuousAt
    simpa [ContinuousAt] using h
  exact squeeze_zero_norm (by simpa [Real.norm_eq_abs] using bound) hstep

private theorem absOfOrderedInterval {u h : ℝ}
    (hu : u ∈ Icc (min 0 h) (max 0 h)) : |u| ≤ |h| := by
  rcases le_total 0 h with hh | hh
  · rw [min_eq_left hh, max_eq_right hh] at hu
    rw [abs_of_nonneg hu.1, abs_of_nonneg hh]
    exact hu.2
  · rw [min_eq_right hh, max_eq_left hh] at hu
    rw [abs_of_nonpos hu.2, abs_of_nonpos hh]
    linarith [hu.1]

private theorem pairedClippedTailsNear {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    {B c L R : ℝ} (hR : R ∈ Ioo (-1 : ℝ) 1) (hLR : L < R) (hc : c ∈ Ioo (-2 : ℝ) 2)
    (hcenter : L + R = c)
    (hbudget : (∫ x in (-1 : ℝ)..max (-1) L, f x) + (∫ x in R..(1 : ℝ), f x) = B) :
    ∃ left right : ℝ → ℝ, left c = L ∧ right c = R ∧
      ContinuousAt left c ∧ ContinuousAt right c ∧
      (∀ z, left z - L ∈ Icc (min 0 (z - c)) (max 0 (z - c)) ∧
        right z - R ∈ Icc (min 0 (z - c)) (max 0 (z - c))) ∧
      (∀ᶠ z in 𝓝 c, right z ∈ Ioo (-1 : ℝ) 1 ∧ left z < right z ∧ z ∈ Ioo (-2 : ℝ) 2 ∧
        left z + right z = z ∧ ((∫ x in (-1 : ℝ)..max (-1) (left z), f x) +
          (∫ x in right z..(1 : ℝ), f x) = B)) := by
  let P : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..max (-1) t, f x
  let U : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, f x
  have hD (t : ℝ) : HasDerivAt U (f t) t := (hf.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hMono : Monotone U := monotone_of_deriv_nonneg (fun x => (hD x).differentiableAt)
    (fun x => (hD x).deriv.symm ▸ hn x)
  have hCont : Continuous P :=
    (continuous_iff_continuousAt.mpr fun x => (hD x).continuousAt).comp
      (continuous_const.max continuous_id)
  have hMonoP : Monotone P := hMono.comp (monotone_const.max monotone_id)
  choose l r hs hm hl hr using fun z : ℝ => pairedCutoffDisplacement hCont hMonoP L R (z - c)
  obtain ⟨hl0, hlc⟩ := continuousAtOfControlledDisplacement fun z => absOfOrderedInterval (hl z)
  obtain ⟨hr0, hrc⟩ := continuousAtOfControlledDisplacement fun z => absOfOrderedInterval (hr z)
  have hrng : ∀ᶠ z in 𝓝 c, r z ∈ Ioo (-1 : ℝ) 1 :=
    hrc (Ioo_mem_nhds (hr0 ▸ hR.1) (hr0 ▸ hR.2))
  have hord : ∀ᶠ z in 𝓝 c, l z < r z := by
    have hpositive : 0 < r c - l c := by rw [hl0, hr0]; linarith
    have h : ∀ᶠ z in 𝓝 c, 0 < r z - l z := (hrc.sub hlc) (Ioi_mem_nhds hpositive)
    exact h.mono fun _ d => sub_pos.mp d
  refine ⟨l, r, hl0, hr0, hlc, hrc, fun z => ⟨hl z, hr z⟩, ?_⟩
  filter_upwards [hrng, hord, Ioo_mem_nhds hc.1 hc.2] with z hzR hzL hz
  refine ⟨hzR, hzL, hz, by linarith [hs z], ?_⟩
  have transfer := hm z
  dsimp [P] at transfer
  rw [max_eq_right hzR.1.le, max_eq_right hR.1.le] at transfer
  rw [tailMass_sub_primitive hf] at hbudget ⊢
  linarith

private theorem pairedResponseFromCutoffs {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    {B c L R : ℝ} (hR : R ∈ Ioo (-1 : ℝ) 1) (hLR : L < R) (hc : c ∈ Ioo (-2 : ℝ) 2)
    (hcenter : L + R = c)
    (hbudget : (∫ x in (-1 : ℝ)..max (-1) L, f x) + (∫ x in R..(1 : ℝ), f x) = B) :
    let H := envelope (Icc (-1 : ℝ) 1) (fun x => -x^2) (densityCap hf) B
    let response := fun z => deriv H (-z) + B * z / 2
    let lowLeft := if L ≤ -1 then 0 else f L
    let lowRight := if L < -1 then 0 else f L
    HasDerivWithinAt response ((L - R) * (lowLeft * f R / (lowLeft + f R))) (Iic c) c ∧
      HasDerivWithinAt response ((L - R) * (lowRight * f R / (lowRight + f R))) (Ici c) c := by
  let H := envelope (Icc (-1 : ℝ) 1) (fun x => -x^2) (densityCap hf) B
  let response := fun z => deriv H (-z) + B * z / 2
  let P : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, f x
  let Q : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, x * f x
  let Pclip : ℝ → ℝ := fun t => P (max (-1) t)
  let Qclip : ℝ → ℝ := fun t => Q (max (-1) t)
  have hP (t : ℝ) : HasDerivAt P (f t) t := (hf.integral_hasStrictDerivAt 0 t).hasDerivAt
  have htf : Continuous (fun t => t * f t) := continuous_id.mul hf
  have hQ (t : ℝ) : HasDerivAt Q (t * f t) t := (htf.integral_hasStrictDerivAt 0 t).hasDerivAt
  obtain ⟨left, right, hL, hR0, hlcont, hrcont, hshifts, hvalid⟩ :=
    pairedClippedTailsNear hf hn hR hLR hc hcenter hbudget
  have hleftAbs (z : ℝ) : |left z - L| ≤ |z - c| := absOfOrderedInterval (hshifts z).1
  have hrightAbs (z : ℝ) : |right z - R| ≤ |z - c| := absOfOrderedInterval (hshifts z).2
  have hnear : ∀ᶠ z in 𝓝 c, response z =
      Qclip (left z) - Qclip (right z) + (Q 1 - Q (-1)) := by
    filter_upwards [hvalid] with z ⟨hzR, hzLR, hz, hzsum, hzbudget⟩
    have hsz : left z + right z = -(-z) := by linarith
    have hz' : -z ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have d := (derivativeAtClippedTails hf (fun x _ => hn x) hzR hzLR hz' hsz hzbudget).deriv
    rw [tailMass_sub_primitive htf] at d
    dsimp [response, H, Qclip, Q]
    rw [d, max_eq_right hzR.1.le]
    ring
  let aMinus : ℝ := if L ≤ -1 then 0 else f L
  let aPlus : ℝ := if L < -1 then 0 else f L
  have hPminus : HasDerivWithinAt Pclip aMinus (Iic L) L := derivativeClippedFromLeft (hP L)
  have hPplus : HasDerivWithinAt Pclip aPlus (Ici L) L := derivativeClippedFromRight (hP L)
  have hQminus : HasDerivWithinAt Qclip (L * aMinus) (Iic L) L := by
    simpa [Qclip, aMinus, mul_ite] using (derivativeClippedFromLeft (c := -1) (hQ L))
  have hQplus : HasDerivWithinAt Qclip (L * aPlus) (Ici L) L := by
    simpa [Qclip, aPlus, mul_ite] using (derivativeClippedFromRight (c := -1) (hQ L))
  have hPright : HasDerivAt Pclip (f R) R := by
    apply (hP R).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hR.1] with t ht
    show P (max (-1) t) = P t
    rw [max_eq_right (le_of_lt ht)]
  have hQright : HasDerivAt Qclip (R * f R) R := by
    apply (hQ R).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hR.1] with t ht
    show Q (max (-1) t) = Q t
    rw [max_eq_right (le_of_lt ht)]
  have combine {s leftSide : Set ℝ} {a : ℝ} (hs : c ∈ s) (ha : 0 ≤ a)
      (hlTends : Tendsto left (𝓝[s] c) (𝓝[leftSide] (left c)))
      (hPL : HasDerivWithinAt Pclip a leftSide (left c))
      (hQL : HasDerivWithinAt Qclip (left c * a) leftSide (left c)) :
      HasDerivWithinAt response ((L - R) * (a * f R / (a + f R))) s c := by
    have hrTends : Tendsto right (𝓝[s] c) (𝓝[univ] (right c)) := by
      rw [nhdsWithin_univ]
      exact hrcont.mono_left nhdsWithin_le_nhds
    have shiftEq : ∀ᶠ z in 𝓝[s] c, left z - left c + (right z - right c) = z - c := by
      filter_upwards [hvalid.filter_mono nhdsWithin_le_nhds] with z hz
      rw [hL, hR0]
      linarith [hz.2.2.2.1]
    have massEq : ∀ᶠ z in 𝓝[s] c,
        Pclip (left z) - Pclip (left c) = Pclip (right z) - Pclip (right c) := by
      filter_upwards [hvalid.filter_mono nhdsWithin_le_nhds] with z hz
      rw [hL, hR0]
      have hm := hz.2.2.2.2
      rw [tailMass_sub_primitive hf] at hbudget hm
      dsimp [Pclip, P]
      rw [max_eq_right hR.1.le, max_eq_right hz.1.1.le]
      linarith
    have d := pairedMomentDerivative ha (hn R) hlTends hrTends
      (Filter.Eventually.of_forall fun z => by simpa [hL] using hleftAbs z)
      (Filter.Eventually.of_forall fun z => by simpa [hR0] using hrightAbs z)
      shiftEq massEq hPL (hR0 ▸ hPright.hasDerivWithinAt)
      (hQL) (by simpa [hR0] using hQright.hasDerivWithinAt (s := univ))
    rw [hL, hR0] at d
    exact (d.add_const (Q 1 - Q (-1))).congr_of_eventuallyEq_of_mem
      (hnear.filter_mono nhdsWithin_le_nhds) hs
  have hnegA : 0 ≤ aMinus := by unfold aMinus; split_ifs <;> simp [hn]
  have hposA : 0 ≤ aPlus := by unfold aPlus; split_ifs <;> simp [hn]
  have hleftTendsto : Tendsto left (𝓝 c) (𝓝 L) := by simpa [ContinuousAt, hL] using hlcont
  constructor
  · apply combine (leftSide := Iic (left c)) self_mem_Iic hnegA
    · rw [hL]
      refine tendsto_nhdsWithin_iff.mpr ⟨hleftTendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [eventually_mem_nhdsWithin (a := c) (s := Iic c)] with z hz
      have hs := (hshifts z).1.2
      rw [max_eq_left (sub_nonpos.mpr hz)] at hs
      exact sub_nonpos.mp hs
    · rwa [hL]
    · rwa [hL]
  · apply combine (leftSide := Ici (left c)) self_mem_Ici hposA
    · rw [hL]
      refine tendsto_nhdsWithin_iff.mpr ⟨hleftTendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [eventually_mem_nhdsWithin (a := c) (s := Ici c)] with z hz
      have hs := (hshifts z).1.1
      rw [min_eq_left (sub_nonneg.mpr hz)] at hs
      exact sub_nonneg.mp hs
    · rwa [hL]
    · rwa [hL]

private theorem upperDensityZeroOnTailMassFiber {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    {r R : ℝ} (hr0 : f r = 0)
    (hbudget : (∫ x in R..(1 : ℝ), f x) = ∫ x in r..(1 : ℝ), f x) : f R = 0 := by
  by_cases hEq : R = r
  · simpa [hEq] using hr0
  let P : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, f x
  have hD (t : ℝ) : HasDerivAt P (f t) t := (hf.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hMono : Monotone P := monotone_of_deriv_nonneg (fun x => (hD x).differentiableAt)
    (fun x => (hD x).deriv.symm ▸ hn x)
  have hMassEq : P R = P r := by
    have h := tailMass_sub_primitive hf (-1) R
    have h' := tailMass_sub_primitive hf (-1) r
    dsimp [P]
    linarith
  have hconst : ∀ t ∈ uIcc R r, P t = P R := by
    intro t ht
    rcases le_total R r with hl | hl
    · rw [uIcc_of_le hl] at ht
      apply le_antisymm
      · rw [hMassEq]
        exact hMono ht.2
      · exact hMono ht.1
    · rw [uIcc_of_ge hl] at ht
      apply le_antisymm
      · exact hMono ht.2
      · rw [hMassEq]
        exact hMono ht.1
  have hWithin := (hasDerivWithinAt_const R (uIcc R r) (P R)).congr_of_mem hconst left_mem_uIcc
  have hUniq := uniqueDiffOn_uIcc hEq R left_mem_uIcc
  exact ((hD R).hasDerivWithinAt.derivWithin hUniq).symm.trans (hWithin.derivWithin hUniq)

private theorem continuousOnPairedTransfer {left right : ℝ → ℝ} {z : ℝ}
    (hl : ∀ᶠ t in 𝓝 z, 0 ≤ left t) (hr : ∀ᶠ t in 𝓝 z, 0 ≤ right t)
    (hleft : ContinuousAt left z ∨ right z = 0) (hright : ContinuousAt right z) :
    ContinuousAt (fun t => left t * right t / (left t + right t)) z := by
  by_cases hzero : right z = 0
  · have hbound : ∀ᶠ t in 𝓝 z, ‖left t * right t / (left t + right t)‖ ≤ right t := by
      filter_upwards [hl, hr] with t hlt hrt
      by_cases hsum : left t + right t = 0
      · simpa [hsum] using hrt
      · have hpos : 0 < left t + right t := lt_of_le_of_ne (add_nonneg hlt hrt) (Ne.symm hsum)
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg hlt hrt) hpos.le), div_le_iff₀ hpos]
        nlinarith only [sq_nonneg (right t)]
    have hT : Tendsto right (𝓝 z) (𝓝 0) := by simpa [ContinuousAt, hzero] using hright
    simpa [ContinuousAt, hzero] using squeeze_zero_norm' hbound hT
  · have hL := hleft.resolve_right hzero
    have hpos : 0 < left z + right z :=
      add_pos_of_nonneg_of_pos (hl.self_of_nhds) (lt_of_le_of_ne (hr.self_of_nhds) (Ne.symm hzero))
    exact (hL.mul hright).div (hL.add hright) hpos.ne'

private theorem upperZeroResponseAt {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    {c L R r : ℝ} (hr0 : f r = 0) (hR : R ∈ Ioo (-1 : ℝ) 1) (hLR : L < R)
    (hc : c ∈ Ioo (-2 : ℝ) 2) (hcenter : L + R = c)
    (hmass : (∫ x in (-1 : ℝ)..max (-1) L, f x) + (∫ x in R..(1 : ℝ), f x) =
      ∫ x in r..(1 : ℝ), f x) :
    let B := ∫ x in r..(1 : ℝ), f x
    let H := envelope (Icc (-1 : ℝ) 1) (fun x => -x^2) (densityCap hf) B
    let response := fun z => deriv H (-z) + B * z / 2
    let a := if L < -1 then 0 else f L
    HasDerivAt response ((L - R) * (a * f R / (a + f R))) c := by
  obtain ⟨hl, hr⟩ := pairedResponseFromCutoffs hf hn hR hLR hc hcenter hmass
  dsimp only at hl hr ⊢
  have hz : L = -1 → f R = 0 := by
    intro hL
    apply upperDensityZeroOnTailMassFiber hf hn hr0
    simpa [hL] using hmass
  have hcurv : (if L ≤ -1 then 0 else f L) * f R / ((if L ≤ -1 then 0 else f L) + f R) =
      (if L < -1 then 0 else f L) * f R / ((if L < -1 then 0 else f L) + f R) := by
    rcases lt_trichotomy L (-1) with hlt | hEq | hgt
    · simp [hlt, hlt.le]
    · simp [hz hEq]
    · simp [not_le.mpr hgt, not_lt.mpr hgt.le]
  rw [hcurv] at hl
  have hunion := hl.union hr
  rw [Iic_union_Ici] at hunion
  exact hunion.hasDerivAt Filter.univ_mem

private theorem upperZeroContinuousResponseDeriv {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    {c L R r : ℝ} (hr0 : f r = 0) (hR : R ∈ Ioo (-1 : ℝ) 1) (hLR : L < R)
    (hc : c ∈ Ioo (-2 : ℝ) 2) (hcenter : L + R = c)
    (hmass : (∫ x in (-1 : ℝ)..max (-1) L, f x) + (∫ x in R..(1 : ℝ), f x) =
      ∫ x in r..(1 : ℝ), f x) :
    let B := ∫ x in r..(1 : ℝ), f x
    let H := envelope (Icc (-1 : ℝ) 1) (fun x => -x^2) (densityCap hf) B
    ContinuousAt (deriv fun z => deriv H (-z) + B * z / 2) c := by
  let B := ∫ x in r..(1 : ℝ), f x
  let H := envelope (Icc (-1 : ℝ) 1) (fun x => -x^2) (densityCap hf) B
  let response := fun z => deriv H (-z) + B * z / 2
  change ContinuousAt (deriv response) c
  obtain ⟨l, u, hl, hu, hcl, hcu, _, hnear⟩ := pairedClippedTailsNear hf hn hR hLR hc hcenter hmass
  let a : ℝ → ℝ := fun z => if l z < -1 then 0 else f (l z)
  let d : ℝ → ℝ := fun z => f (u z)
  have hDc : ContinuousAt d c := hf.continuousAt.comp hcu
  have ha_or_zero : ContinuousAt a c ∨ d c = 0 := by
    rcases lt_trichotomy L (-1) with hlt | heq | hgt
    · left
      have hconst : ContinuousAt (fun _ : ℝ => (0 : ℝ)) c := continuousAt_const
      apply hconst.congr
      have hlocal : ∀ᶠ z in 𝓝 c, l z < -1 := hcl (Iio_mem_nhds (hl ▸ hlt))
      exact hlocal.mono fun z hz => by simp [a, hz]
    · right
      change f (u c) = 0
      rw [hu]
      apply upperDensityZeroOnTailMassFiber hf hn hr0
      simpa [heq] using hmass
    · left
      apply (hf.continuousAt.comp hcl).congr
      have hlocal : ∀ᶠ z in 𝓝 c, -1 < l z := hcl (Ioi_mem_nhds (hl ▸ hgt))
      exact hlocal.mono fun z hz => by simp [a, not_lt.mpr hz.le]
  have hcont := continuousOnPairedTransfer
    (Filter.Eventually.of_forall fun z => by dsimp [a]; split_ifs <;> simp [hn])
    (Filter.Eventually.of_forall fun z => hn (u z)) ha_or_zero hDc
  apply ((hcl.sub hcu).mul hcont).congr
  filter_upwards [hnear] with z hz
  exact (upperZeroResponseAt hf hn hr0 hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2).deriv.symm

private theorem quadraticCutoffBoundaryUpperZero {f : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ t, 0 ≤ f t) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (hr0 : f r = 0) :
    let B := (densityCap hf : Measure ℝ).real (Ioc r 1)
    let H := envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) (densityCap hf) B
    ContDiffAt ℝ 2 H (1 - r) ∧ HasDerivAt (deriv H) (B / 2) (1 - r) := by
  let B : ℝ := ∫ x in r..(1 : ℝ), f x
  let H := envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) (densityCap hf) B
  let b := 1 - r
  let c := -b
  let response := fun z => deriv H (-z) + B * z / 2
  have hB : (densityCap hf : Measure ℝ).real (Ioc r 1) = B := by
    have h := (tail_readouts hf (fun t _ => hn t) (le_refl (-1 : ℝ)) hr.1.le hr.2.le).1
    simpa [B] using h
  simp only [hB]
  change ContDiffAt ℝ 2 H b ∧ HasDerivAt (deriv H) (B / 2) b
  have hcenter : -1 + r = c := by dsimp [c, b]; ring
  have hc : c ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hmass : (∫ x in (-1 : ℝ)..max (-1) (-1), f x) + (∫ x in r..(1 : ℝ), f x) = B := by
    simp [B]
  have hresponseBase : HasDerivAt response 0 c := by
    simpa [response, H, B, hr0] using
      (upperZeroResponseAt hf hn hr0 hr hr.1 hc hcenter hmass)
  have hsecond {z d : ℝ} (hd : HasDerivAt response d (-z)) :
      HasDerivAt (deriv H) (B / 2 - d) z := by
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) z := (hasDerivAt_id z).neg
    have hlinear : HasDerivAt (fun x : ℝ => (B / 2) * x) (B / 2) z := by
      simpa using (hasDerivAt_id z).const_mul (B / 2)
    have h := (hd.comp z hneg).add hlinear
    convert h using 1
    · funext x
      change deriv H x = response (-x) + (B / 2) * x
      simp only [response, neg_neg]
      ring
    · ring
  have hbase : HasDerivAt (deriv H) (B / 2) b := by
    simpa using hsecond (z := b) hresponseBase
  refine ⟨?_, hbase⟩
  obtain ⟨l, u, hl, hu, hcl, hcu, _, hnear⟩ := pairedClippedTailsNear hf hn hr hr.1 hc hcenter hmass
  have hN : ∀ᶠ z in 𝓝 c, DifferentiableAt ℝ H (-z) ∧
      DifferentiableAt ℝ response z ∧ ContinuousAt (deriv response) z := by
    filter_upwards [hnear] with z ⟨hzU, hzLU, hz, hzS, hzM⟩
    have hzneg : -z ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hd := derivativeAtClippedTails hf (fun t _ => hn t) hzU hzLU hzneg
      (by linarith [hzS]) hzM
    have hs := upperZeroResponseAt hf hn hr0 hzU hzLU hz hzS hzM
    have hcont := upperZeroContinuousResponseDeriv hf hn hr0 hzU hzLU hz hzS hzM
    exact ⟨hd.differentiableAt, hs.differentiableAt, hcont⟩
  have hneg : Tendsto (fun z : ℝ => -z) (𝓝 b) (𝓝 c) := continuous_neg.continuousAt
  have hNb : ∀ᶠ z in 𝓝 b, DifferentiableAt ℝ H z ∧
      HasDerivAt (deriv H) (B / 2 - deriv response (-z)) z ∧
      ContinuousAt (deriv response) (-z) := by
    filter_upwards [hneg hN] with z hz
    have hz' : DifferentiableAt ℝ H (-(-z)) ∧
        DifferentiableAt ℝ response (-z) ∧ ContinuousAt (deriv response) (-z) := hz
    exact ⟨by simpa using hz'.1, hsecond hz'.2.1.hasDerivAt, hz'.2.2⟩
  have heq : deriv (deriv H) =ᶠ[𝓝 b] fun z => B / 2 - deriv response (-z) :=
    hNb.mono fun _ hz => hz.2.1.deriv
  have hregular : ∀ᶠ z in 𝓝 b, DifferentiableAt ℝ H z ∧ DifferentiableAt ℝ (deriv H) z ∧
      ContinuousAt (deriv (deriv H)) z := by
    filter_upwards [hNb, heq.eventually_nhds] with z hz he
    have hcont : ContinuousAt (fun t => B / 2 - deriv response (-t)) z :=
      continuousAt_const.sub (hz.2.2.comp (continuous_neg.continuousAt (x := z)))
    exact ⟨hz.1, hz.2.1.differentiableAt, hcont.congr (Filter.EventuallyEq.symm he)⟩
  obtain ⟨s, hsEvidence, hsOpen, hb⟩ := mem_nhds_iff.mp hregular
  have hCd : ContDiffOn ℝ 2 H s := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hsOpen]
    refine ⟨fun z hz => (hsEvidence hz).1.differentiableWithinAt, by simp, ?_⟩
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hsOpen]
    exact ⟨fun z hz => (hsEvidence hz).2.1.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr fun z hz => (hsEvidence hz).2.2.continuousWithinAt⟩
  exact hCd.contDiffAt (hsOpen.mem_nhds hb)

/-- At the fixed-budget boundary where the lower tail reaches the carrier endpoint,
the quadratic envelope is locally twice continuously differentiable exactly when at least
one of the two endpoint densities vanishes. Its curvature then equals half the budget. -/
theorem quadratic_cutoff_boundary_smoothness {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hn : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ f x)
    {C : FiniteMeasure ℝ}
    (hC : (C : Measure ℝ) = (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
      (fun x => ENNReal.ofReal (f x)))
    {r B : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (hB : (C : Measure ℝ).real (Ioc r 1) = B) :
    let b := 1 - r
    let H := envelope (Icc (-1 : ℝ) 1) (fun t => -t^2) C B
    (ContDiffAt ℝ 2 H b ↔ f (-1) * f r = 0) ∧
      (f (-1) * f r = 0 → HasDerivAt (deriv H) (B / 2) b) := by
  by_cases hfr : f r = 0
  · subst B
    let project : ℝ → Icc (-1 : ℝ) 1 := projIcc (-1) 1 (by norm_num)
    let g : ℝ → ℝ := fun x => f (project x)
    have hg : Continuous g :=
      (continuousOn_iff_continuous_domRestrict.mp hf).comp continuous_projIcc
    have hgn (x : ℝ) : 0 ≤ g x := hn (project x) (project x).property
    have heq (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : g x = f x := by
      simp [g, project, projIcc_of_mem _ hx]
    have hgr : g r = 0 := (heq r ⟨hr.1.le, hr.2.le⟩).trans hfr
    have hcap : C = densityCap hg := by
      apply FiniteMeasure.toMeasure_injective
      rw [hC]
      change (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (f x)) =
        (volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (g x))
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
      simp [heq x hx]
    subst C
    have h := quadraticCutoffBoundaryUpperZero hg hgn hr hgr
    simpa [hfr] using h
  · have hpos := lt_of_le_of_ne (hn r ⟨hr.1.le, hr.2.le⟩) (Ne.symm hfr)
    obtain ⟨_, _, _, _, hcont, hderiv⟩ := quadratic_cutoff_boundary_nonnegative hf hn hC hr hpos hB
    exact ⟨by simpa [mul_eq_zero, hfr] using hcont, by simpa [mul_eq_zero, hfr] using hderiv⟩

end CostTransport.CutoffEnvelope
