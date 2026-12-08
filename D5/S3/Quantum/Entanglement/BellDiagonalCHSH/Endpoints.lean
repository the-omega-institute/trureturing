/- GID: D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Endpoints
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/BellDiagonalCHSH/Endpoints
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp onset and saturation limits for the Bell-diagonal CHSH area. -/

import D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Violation

/-! Quantitative area estimates at the two ends of the unsaturated interval. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Entanglement.BellDiagonalCHSH

open Set MeasureTheory Filter
open scoped ENNReal Topology

private noncomputable def wedge (c t : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ 1-p.1 ∧ 1-p.1 ≤ t ∧ c+(1-p.1)/2 ≤ p.2 ∧ p.2 ≤ c+1-p.1}

private theorem wedge_volume (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    volume (wedge c t) = ENNReal.ofReal (t^2/4) := by
  have hset : (fun p => planeLinear (-1) 0 (1/2) 1 p + (1,c)) '' triangle 0 t (1/2) =
      wedge c t := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨d,w⟩,⟨⟨hd,hdt⟩,hw,hwd⟩,he⟩
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      simp [planeLinear] at hx hy
      change 0 ≤ d at hd
      change d ≤ t at hdt
      change 0 ≤ w at hw
      change w ≤ (1/2)*(d-0) at hwd
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    · rintro ⟨hx,hxt,hy,hyt⟩
      change 0 ≤ 1-x at hx
      change 1-x ≤ t at hxt
      change c+(1-x)/2 ≤ y at hy
      change y ≤ c+1-x at hyt
      refine ⟨(1-x,y-c-(1-x)/2), ⟨⟨hx,hxt⟩, ?_, ?_⟩, ?_⟩
      · change 0 ≤ y-c-(1-x)/2
        linarith
      · change y-c-(1-x)/2 ≤ (1/2)*(1-x-0)
        linarith
      · apply Prod.ext <;> simp [planeLinear]; ring
  rw [← hset, volume_planeAffine, volume_triangle ht (by norm_num)]
  have hdet : |(-1 : ℝ) * 1 - 0 * (1/2)| = 1 := by norm_num
  rw [hdet, ENNReal.ofReal_one, one_mul]
  congr 1
  ring

private theorem ordered_ne_top {c : ℝ} (hc : c < 1) : volume (ordered c) ≠ ∞ := by
  rw [volume_ordered hc]
  finiteness

private theorem orderedSublevel_measurable (c r : ℝ) :
    MeasurableSet (orderedSublevel c r) :=
  (ordered_measurable c).inter (measurableSet_le (continuous_score c).measurable measurable_const)

private theorem violation_eq_wedge_ratio {c : ℝ} (hc : c < 1) :
    violation c = volume.real (ordered c \ orderedSublevel c 1) / ((1-c)^2/12) := by
  have hvol : volume.real (ordered c) = (1-c)^2/12 := by
    rw [measureReal_def, volume_ordered hc, ENNReal.toReal_ofReal (by positivity)]
  rw [measureReal_sdiff (fun _ hp => hp.1) (orderedSublevel_measurable c 1) (ordered_ne_top hc),
    violation, cdf_eq_sectorCDF hc, sectorCDF, hvol]
  field_simp

/-- Two wedges bound the violating area uniformly through the quartic onset. -/
theorem violation_small_bounds {c : ℝ} (hc : 0 < c) (hsmall : c ≤ 1/8) :
    3*c^4 / (4*(1-c)^2) ≤ violation c ∧
      violation c ≤ 3*c^4 / (4*(1-c)^2*(1-c-c^2)^2) := by
  have hc1 : c < 1 := by linarith
  have hc2 : c^2 ≤ 1/64 := by
    convert (sq_le_sq₀ hc.le (by norm_num : (0 : ℝ) ≤ 1/8)).2 hsmall using 1; norm_num
  have hden : 1 < 2*(1-c-c^2) := by linarith
  have hupper0 : 0 ≤ c^2/(2*(1-c-c^2)) := by positivity
  let S := ordered c \ orderedSublevel c 1
  have h₁ : wedge c (c^2/2) ⊆ S := by
    rintro ⟨x,y⟩ ⟨hd,hdt,hy,hyt⟩
    change 0 ≤ 1-x at hd
    change 1-x ≤ c^2/2 at hdt
    change c+(1-x)/2 ≤ y at hy
    change y ≤ c+1-x at hyt
    have hxy : y ≤ x := by linarith
    have hp : (x,y) ∈ ordered c := by
      refine ⟨⟨?_,?_,?_⟩,?_,hxy⟩
      · change c ≤ x
        linarith
      · change c ≤ y
        linarith
      · change c ≤ 1+2*c-x-y
        linarith
      · change 1+2*c-x-y ≤ y
        linarith
    refine ⟨hp, ?_⟩
    rintro ⟨_,hs⟩
    rw [Real.sqrt_le_iff, scoreSq_ordered hc.le hp] at hs
    have hs := hs.2
    change x^2+y^2 ≤ 1^2 at hs
    have hys := (sq_le_sq₀ hc.le (by linarith : 0 ≤ y)).2 (show c ≤ y by linarith)
    rcases eq_or_lt_of_le hd with h | h
    · have hx : x = 1 := by linarith
      rw [hx] at hs
      nlinarith [sq_pos_of_pos hc]
    · nlinarith [sq_pos_of_pos h]
  have h₂ : S ⊆ wedge c (c^2/(2*(1-c-c^2))) := by
    rintro ⟨x,y⟩ ⟨hp, hs⟩
    have ⟨⟨hx,hy,hz⟩,hzy,hyx⟩ := hp
    change c ≤ x at hx
    change c ≤ y at hy
    change c ≤ 1+2*c-x-y at hz
    change 1+2*c-x-y ≤ y at hzy
    change y ≤ x at hyx
    have hgt : 1 < x^2+y^2 := by
      by_contra! hh
      apply hs
      exact ⟨hp, by rw [Real.sqrt_le_iff, scoreSq_ordered hc.le hp]; exact ⟨by norm_num, by simpa only [one_pow] using hh⟩⟩
    have hyx2 := (sq_le_sq₀ (hc.le.trans hy) (hc.le.trans hx)).2 hyx
    have hxlo : 2/3 < x := by
      by_contra! hlo
      have hf := (sq_le_sq₀ (hc.le.trans hx) (by norm_num : (0 : ℝ) ≤ 2/3)).2 hlo
      nlinarith
    have hxu : x ≤ 1 := by linarith
    have hys := (sq_le_sq₀ (hc.le.trans hy) (by linarith : 0 ≤ c+1-x)).2
      (show y ≤ c+1-x by linarith)
    have hgt' : 2*(1-x)*(1-c-(1-x)) < c^2 := by nlinarith
    have hh : (1-x) ≤ 2*(1-x)*(1-c-(1-x)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hxu)
        (show 0 ≤ 2*(1-c-(1-x))-1 by linarith)]
    have hd : 1-x < c^2 := hh.trans_lt hgt'
    refine ⟨by linarith, (le_div_iff₀ (by linarith)).2 ?_, by linarith, by linarith⟩
    exact (show (1-x)*(2*(1-c-c^2)) ≤ 2*(1-x)*(1-c-(1-x)) by
      nlinarith [mul_nonneg (sub_nonneg.mpr hxu) (sub_nonneg.mpr hd.le)]).trans hgt'.le
  have ha := measureReal_mono h₁ (measure_ne_top_of_subset (sdiff_subset : S ⊆ ordered c)
    (ordered_ne_top hc1))
  have hb := measureReal_mono h₂ (by rw [wedge_volume c hupper0]; finiteness)
  rw [measureReal_def, wedge_volume c (by positivity : 0 ≤ c^2/2),
    ENNReal.toReal_ofReal (by positivity)] at ha
  rw [show volume.real (wedge c (c^2/(2*(1-c-c^2)))) =
      (volume (wedge c (c^2/(2*(1-c-c^2))))).toReal from rfl, wedge_volume c hupper0, ENNReal.toReal_ofReal (by positivity)] at hb
  rw [violation_eq_wedge_ratio hc1]
  change _ ≤ volume.real S / _ ∧ volume.real S / _ ≤ _
  constructor
  · convert div_le_div_of_nonneg_right ha (by positivity : 0 ≤ (1-c)^2/12) using 1
    field_simp
    ring
  · refine (div_le_div_of_nonneg_right hb (by positivity : 0 ≤ (1-c)^2/12)).trans_eq ?_
    field_simp
    ring


theorem violation_quartic_limit :
    Tendsto (fun c => violation c / c^4) (𝓝[>] (0 : ℝ)) (𝓝 (3/4)) := by
  let l := fun c : ℝ => 3/(4*(1-c)^2)
  let u := fun c : ℝ => 3/(4*(1-c)^2*(1-c-c^2)^2)
  have hl : ContinuousAt l 0 := by
    apply continuousAt_const.div
    · fun_prop
    · norm_num
  have hu : ContinuousAt u 0 := by
    apply continuousAt_const.div
    · fun_prop
    · norm_num
  have hl' : Tendsto l (𝓝[>] (0 : ℝ)) (𝓝 (3/4)) := by
    simpa [l, ContinuousWithinAt] using (hl.continuousWithinAt (s := Ioi 0))
  have hu' : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (3/4)) := by
    simpa [u, ContinuousWithinAt] using (hu.continuousWithinAt (s := Ioi 0))
  have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c ∧ c ≤ 1/8 := by
    have hlt : ∀ᶠ c in 𝓝 (0 : ℝ), c < 1/8 := Iio_mem_nhds (by norm_num)
    have hp : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c := self_mem_nhdsWithin
    exact hp.and ((hlt.filter_mono nhdsWithin_le_nhds).mono fun _ hc => hc.le)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl' hu' ?_ ?_
  · filter_upwards [hev] with c hc
    apply (le_div_iff₀ (pow_pos hc.1 4)).2
    convert (violation_small_bounds hc.1 hc.2).1 using 1
    unfold l
    ring
  · filter_upwards [hev] with c hc
    apply (div_le_iff₀ (pow_pos hc.1 4)).2
    convert (violation_small_bounds hc.1 hc.2).2 using 1
    unfold u
    ring

private theorem volume_triangle_real {a b : ℝ} (h : a ≤ b) :
    volume.real (triangle a b 3) = 3/2*(b-a)^2 := by
  rw [measureReal_def, volume_triangle h (by norm_num), ENNReal.toReal_ofReal (by positivity)]

private theorem lower_gap (c : ℝ) : 1 - lower c = (2 * Real.sqrt 2 / 3) * (critical-c) := by
  conv_lhs => rw [← lower_critical]
  unfold lower
  ring

/-- A truncated line wedge fits inside the disk. The omitted strip has cubic area. -/
theorem saturation_area_bounds {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (hb : 1 ≤ right c) (he : 0 ≤ 1-lower c) (he' : 1-lower c ≤ 1/9) :
    let e := 1-lower c
    3/2 * e^2 - 27*e^3 ≤ (1-violation c)*((1-c)^2/12) ∧
      (1-violation c)*((1-c)^2/12) ≤ 3/2 * e^2 := by
  let a := lower c
  let e := 1-a
  let T := triangle a (right c) 3 ∩ disk 1
  have he0 : 0 ≤ e := he
  have he1 : e ≤ 1/9 := he'
  have hcut : a ≤ 1-9*e^2 := by
    dsimp [e] at he0 he1 ⊢
    nlinarith [mul_nonneg he0 (show 0 ≤ 1-9*(1-a) by linarith)]
  have hsub₁ : triangle a (1-9*e^2) 3 ⊆ T := by
    rintro ⟨x,y⟩ ⟨⟨hx,hx'⟩,hy,hy'⟩
    change a ≤ x at hx
    change x ≤ 1-9*e^2 at hx'
    change 0 ≤ y at hy
    change y ≤ 3*(x-a) at hy'
    have hx1 : x ≤ 1 := by nlinarith [sq_nonneg e]
    have hx0 := (lower_nonneg hc).trans hx
    have hy3 : y ≤ 3*e := by dsimp [e]; linarith
    have hy2 := (sq_le_sq₀ hy (by positivity : 0 ≤ 3*e)).2 hy3
    have hx2 : x^2 ≤ x := by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
    exact ⟨⟨⟨hx,hx1.trans hb⟩,hy,hy'⟩, by change x^2+y^2 ≤ 1^2; nlinarith⟩
  have hsub₂ : T ⊆ triangle a 1 3 := by
    rintro ⟨x,y⟩ ⟨⟨⟨hx,_⟩,hy,hy'⟩,hs⟩
    change a ≤ x at hx
    change x^2+y^2 ≤ 1^2 at hs
    have hx1 := (sq_le_sq₀ ((lower_nonneg hc).trans hx) (by norm_num : (0 : ℝ) ≤ 1)).1
      (show x^2 ≤ 1^2 by nlinarith [sq_nonneg y])
    exact ⟨⟨hx,hx1⟩,hy,hy'⟩
  have hne : volume (triangle a 1 3) ≠ ∞ := by
    rw [volume_triangle (sub_nonneg.mp he0) (by norm_num : (0 : ℝ) ≤ 3)]
    finiteness
  have h₁ := measureReal_mono hsub₁ (measure_ne_top_of_subset hsub₂ hne)
  have h₂ := measureReal_mono hsub₂ hne
  rw [volume_triangle_real hcut] at h₁
  rw [volume_triangle_real (sub_nonneg.mp he0)] at h₂
  have hvol : (1-violation c)*((1-c)^2/12) = volume.real T := by
    rw [violation, sub_sub_cancel, cdf_eq_sectorCDF hc', sectorCDF, measureReal_def,
      measureReal_def, volume_ordered hc', ENNReal.toReal_ofReal (by positivity),
      ← volume_rotate (orderedSublevel c 1), image_orderedSublevel hc (by norm_num)]
    change (volume T).toReal / ((1-c)^2/12) * ((1-c)^2/12) = _
    exact div_mul_cancel₀ _ (by positivity)
  change 3/2*e^2-27*e^3 ≤ _ ∧ _ ≤ 3/2*e^2
  rw [hvol]
  refine ⟨?_,h₂⟩
  have heq : 1-9*e^2-a = e-9*e^2 := by dsimp [e]; ring
  rw [heq] at h₁
  exact (show 3/2*e^2-27*e^3 ≤ 3/2*(e-9*e^2)^2 by nlinarith [sq_nonneg (e^2)]).trans h₁

theorem violation_saturation_limit :
    Tendsto (fun c => (1 - violation c) / (critical-c)^2) (𝓝[<] critical)
      (𝓝 (16/(1-critical)^2)) := by
  let l := fun c : ℝ =>
    (16 - 324*(2*Real.sqrt 2/3)^3*(critical-c))/(1-c)^2
  let u := fun c : ℝ => 16/(1-c)^2
  have hc1 := critical_mem.2
  have hl : ContinuousAt l critical := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    exact pow_ne_zero _ (by linarith)
  have hu : ContinuousAt u critical := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    exact pow_ne_zero _ (by linarith)
  have hl' : Tendsto l (𝓝[<] critical) (𝓝 (16/(1-critical)^2)) := by
    simpa [l, ContinuousWithinAt] using (hl.continuousWithinAt (s := Iio critical))
  have hu' : Tendsto u (𝓝[<] critical) (𝓝 (16/(1-critical)^2)) :=
    hu.continuousWithinAt
  have hright : Continuous right := by unfold right; fun_prop
  have hright' : 1 < right critical := by
    have hs : 0 < Real.sqrt 2 := by positivity
    have hs' := Real.one_lt_sqrt_two
    unfold right critical
    apply (lt_div_iff₀ hs).2
    have h := (lt_div_iff₀ hs).mpr (show (2*Real.sqrt 2-1) * Real.sqrt 2 < 3 by
      rw [sub_mul, mul_assoc, ← pow_two, sqrt_two_sq]
      linarith)
    linarith
  have hev : ∀ᶠ c in 𝓝[<] critical, c < critical ∧ 0 ≤ c ∧ 1 ≤ right c ∧ 1-lower c ≤ 1/9 := by
    have h₁' : ∀ᶠ c in 𝓝 critical, 0 < c := Ioi_mem_nhds critical_mem.1
    have h₁ := h₁'.filter_mono (nhdsWithin_le_nhds : 𝓝[<] critical ≤ 𝓝 critical)
    have h₂' : ∀ᶠ c in 𝓝 critical, 1 < right c :=
      hright.continuousAt (Ioi_mem_nhds hright')
    have h₂ := h₂'.filter_mono (nhdsWithin_le_nhds : 𝓝[<] critical ≤ 𝓝 critical)
    have he : Continuous (fun c => 1-lower c) := by unfold lower; fun_prop
    have h₃' : ∀ᶠ c in 𝓝 critical, 1-lower c < 1/9 :=
      he.continuousAt (Iio_mem_nhds (by rw [lower_critical]; norm_num))
    have h₃ := h₃'.filter_mono (nhdsWithin_le_nhds : 𝓝[<] critical ≤ 𝓝 critical)
    have hlt : ∀ᶠ c in 𝓝[<] critical, c < critical := self_mem_nhdsWithin
    filter_upwards [hlt, h₁, h₂, h₃] with c hc h0 hb he
    exact ⟨hc,h0.le,hb.le,he.le⟩
  have hk : (2*Real.sqrt 2/3)^2 = 8/9 := by
    rw [div_pow, mul_pow, sqrt_two_sq]
    norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl' hu' ?_ ?_
  · filter_upwards [hev] with c ⟨hc,h0,hb,he⟩
    have hδ : 0 < critical-c := sub_pos.mpr hc
    have hden : 0 < (1-c)^2 := sq_pos_of_pos (by linarith)
    have h := (saturation_area_bounds h0 (hc.trans hc1) hb (by rw [lower_gap]; positivity) he).1
    rw [lower_gap, mul_pow, hk, mul_pow] at h
    apply (le_div_iff₀ (pow_pos hδ 2)).mpr
    unfold l
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    nlinarith only [h]
  · filter_upwards [hev] with c ⟨hc,h0,hb,he⟩
    have hδ : 0 < critical-c := sub_pos.mpr hc
    have hden : 0 < (1-c)^2 := sq_pos_of_pos (by linarith)
    have h := (saturation_area_bounds h0 (hc.trans hc1) hb (by rw [lower_gap]; positivity) he).2
    rw [lower_gap, mul_pow, hk] at h
    apply (div_le_iff₀ (pow_pos hδ 2)).mpr
    unfold u
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hden).mpr
    nlinarith only [h]

end D5.S3.Quantum.Entanglement.BellDiagonalCHSH
