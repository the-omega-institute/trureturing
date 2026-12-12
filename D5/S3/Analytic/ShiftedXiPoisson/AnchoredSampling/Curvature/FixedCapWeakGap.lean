/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapWeakGap
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapWeakGap
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Sharp weak-gap curvature asymptotics at a fixed cap. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Localization
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Anchor
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Gap
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Profile

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial PureAnchorCurvatureLimit WeightedCappedLimit

open private diagonalCurvature_unique_minimum from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
open private anchorCompactDirections from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit
open private fixedCap_inner_hessian_nonneg fixedCap_outer_hessian_nonneg hessian_add_weights
  pure_anchor_glb_image feasible_nonempty
  fixed_cap_weighted_infimum_tendsto fixed_cap_weighted_level_localization from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Localization
open private critical_anchor_uniform_lower subcritical_anchor_uniform_lower continuous_quotients_of_entries
  gapCoefficient gap_coefficient_at_zero subcriticalSlope subcriticalSlope_pos subcritical_slope_limit
  antiDirection antiDirection_unit antiDirection_sum anchor_trial_exact
  radialCoefficient critical_radial_decomposition critical_radial_quadratic_coefficient from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Anchor
open private halfGap fixed_cap_regularized_gap_mixtures from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Gap
open private linear_profile_minimum quadratic_profile_minimum two_term_model_scaled_infimum
  combine_regularized_lower combine_regularized_trial from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Profile

private noncomputable def anchorScaleCoefficient (c m : ℝ) :=
  (30*(c*m)^2-33*c*m+36)/((1-c*m)*m^7)

private noncomputable def radialScaleCoefficient (c m : ℝ) :=
  c*(76-106*(c*m)+72*(c*m)^2)/(4*(1-c*m)^2*m^6)

private theorem anchorScaleCoefficient_pos {c m : ℝ} (hm : 0 < m) (hx : c*m < 1) :
    0 < anchorScaleCoefficient c m := by
  have hp : 0 < 30*(c*m)^2-33*c*m+36 := by nlinarith only [sq_nonneg (c*m-11/20)]
  have hd : 0 < (1-c*m)*m^7 := by have := sub_pos.mpr hx; positivity
  exact div_pos hp hd

private theorem leadingGap_pos {c m : ℝ} (hm : 0 < m) (hx : c*m < 1) :
    0 < leadingGap c m := by
  have hp : 0 < (c*m)^2-2*c*m+4 := by nlinarith only [sq_nonneg (c*m-1)]
  have hd : 0 < 4*m^2*(2-c*m)*(1-c*m) := by
    have h1 := sub_pos.mpr hx
    have h2 : 0 < 2-c*m := by linarith
    positivity
  exact div_pos hp hd

private theorem repeated_root_radial_lower {c : ℝ} (hc : c ∈ Ioo 0 1)
    (hRoot : anchorRadialNumerator c=0) {r : ℝ}
    (hr : r < radialScaleCoefficient c 1) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 ((1 : ℝ),0),
       0 ≤ p.2 → p.1+p.2 ≤ 1 →
        diagonalCurvature c 1+r*p.2^2 ≤ diagonalCurvature c p.1 := by
  obtain ⟨hPos,hT⟩ := critical_radial_quadratic_coefficient (m := 1)
    hc.1 zero_lt_one (by simpa using hc.2) (by simpa using hRoot)
  have hr' : max 0 r < radialScaleCoefficient c 1 := max_lt hPos hr
  have hM : ContinuousAt (fun p : ℝ × ℝ => p.1) ((1 : ℝ),0) := continuous_fst.continuousAt
  have hC : ContinuousAt (fun p : ℝ × ℝ => c*p.1) ((1 : ℝ),0) := by fun_prop
  have hRadial := (hT.comp hM.tendsto).eventually (Ioi_mem_nhds hr')
  filter_upwards [hM.eventually (Ioi_mem_nhds zero_lt_one),
    hC.eventually (Iio_mem_nhds (show c*1 < 1 by simpa using hc.2)),hRadial] with p hPosP hCP hRP hg hV
  have hDiff := critical_radial_decomposition (c := c) (m := 1) hc.1 zero_lt_one hPosP
    (by simpa using hc.2) hCP (by simpa using hRoot)
  have hCoeff : 0 ≤ radialCoefficient c (c*1) p.1 := (le_max_left _ _).trans hRP.le
  have hComp : p.2 ^ 2 ≤ (p.1-1)^2 := by
    rw [show (p.1-1)^2 = (1-p.1)^2 by ring]
    exact (sq_le_sq₀ hg (by linarith)).2 (by linarith)
  have hComp' := mul_le_mul_of_nonneg_left hComp hCoeff
  have hrP : r ≤ radialCoefficient c (c*1) p.1 :=
    (le_max_right _ _).trans hRP.le
  have hLow := mul_le_mul_of_nonneg_right hrP (sq_nonneg p.2)
  linarith only [hDiff,hComp',hLow]


private theorem fixed_cap_local_anchor_gain {ι : Type*} {l : Filter ι}
    {c rho : ℝ} (hc : c ∈ Ioo 0 1) (hr : 0 < rho) (hRoot : anchorRadialNumerator rho=0)
    {p : ι → (ℝ × ℝ) × (ℝ × ℝ)}
    (hValid : ∀ᶠ i in l, p i ∈ cappedUnitDirections)
    (hLoc : Tendsto (fun i => ((p i).1,(p i).2.1+(p i).2.2)) l
      (𝓝 ((min 1 (rho/c),min 1 (rho/c)),0))) :
    let m := min 1 (rho/c)
    let n : ℕ := if c < rho then 1 else 2
    let a := if c < rho then subcriticalSlope c
      else anchorScaleCoefficient c m + if c = rho then radialScaleCoefficient c 1 else 0
    ∀ η > 0, ∀ᶠ i in l, diagonalCurvature c m + (1-η)*a*(halfGap (p i).1)^n ≤
      lineHessian (normalizeCost 1 0 0 c) (p i).1 (p i).2 := by
  dsimp only
  intro η hη
  let w := min 1 (rho/c)
  let z := fun i => (p i).1
  let u := fun i => ((z i).1+(z i).2)/2
  let g := fun i => halfGap (z i)
  have hMLoc : Tendsto (fun i => (u i,g i)) l (𝓝 (w,0)) := by
    let F := fun z : ℝ × ℝ => ((z.1+z.2)/2,halfGap z)
    have hF : Continuous F := by unfold F halfGap; fun_prop
    have hEq : F (w,w) = (w,0) := by apply Prod.ext <;> simp [F,halfGap] <;> ring
    have hDepth : Tendsto z l (𝓝 (w,w)) :=
      continuous_fst.continuousAt.tendsto.comp hLoc
    rw [← hEq]
    exact hF.continuousAt.tendsto.comp hDepth
  have hChart (i : ι) : (u i-g i,u i+g i) = z i := by
    apply Prod.ext <;> dsimp [u,g,halfGap] <;> ring
  have hGeom : ∀ᶠ i in l, 0 < g i ∧ u i+g i ≤ 1 ∧ u i ∈ Ioc 0 1 := by
    filter_upwards [hValid] with i hi
    have hg : 0 < g i := div_pos (sub_pos.mpr hi.1.2.1) (by norm_num)
    have hV : u i+g i ≤ 1 := by rw [show u i+g i=(z i).2 from congrArg Prod.snd (hChart i)]; exact hi.1.2.2
    have hm : 0 < u i := by dsimp [u,z]; linarith [hi.1.1,hi.1.2.1]
    exact ⟨hg,hV,hm,by linarith⟩
  by_cases hSub : c < rho
  · have hw : w=1 := min_eq_left ((one_le_div hc.1).2 hSub.le)
    have hC : (1-η)*subcriticalSlope c < subcriticalSlope c := by
      linarith only [mul_pos hη (subcriticalSlope_pos hc hSub hRoot)]
    have hLocal := subcritical_anchor_uniform_lower hc hSub hRoot hC
    rw [hw] at hMLoc
    simp only [ite_eq_left hSub,pow_one]
    filter_upwards [hMLoc.eventually hLocal,hGeom,hValid] with i hi hG hV
    have h := hi hG.1 hG.2.1 _ hV.2
    rw [hChart i] at h
    change diagonalCurvature c w+(1-η)*subcriticalSlope c*g i ≤ _
    rw [hw]
    exact h
  · have hSuper : rho ≤ c := le_of_not_gt hSub
    have hw : w = rho/c := min_eq_right ((div_le_one hc.1).2 hSuper)
    have hCW : c*w=rho := by rw [hw]; field_simp [hc.1.ne']
    have hW : w ∈ Ioc (0 : ℝ) 1 := (diagonalCurvature_unique_minimum hc hr hRoot).1
    have hCX : c*w < 1 := (mul_le_of_le_one_right hc.1.le hW.2).trans_lt hc.2
    have hKPos := anchorScaleCoefficient_pos hW.1 hCX
    have hK : (1-η)*anchorScaleCoefficient c w < anchorScaleCoefficient c w := by
      linarith only [mul_pos hη hKPos]
    have hLocal := critical_anchor_uniform_lower hW.1 hCX (by rwa [hCW]) hK
    by_cases hCrit : c=rho
    · have hw1 : w=1 := min_eq_left ((one_le_div hc.1).2 hCrit.le)
      obtain ⟨hR,_⟩ := critical_radial_quadratic_coefficient hc.1 (m := 1) zero_lt_one
        (by simpa using hc.2) (by simpa [hCrit] using hRoot)
      have hRPos : 0 < radialScaleCoefficient c 1 := hR
      have hRlt : (1-η)*radialScaleCoefficient c 1 < radialScaleCoefficient c 1 := by
        linarith only [mul_pos hη hRPos]
      have hRadial := repeated_root_radial_lower hc (by rwa [hCrit]) hRlt
      have hRadialAt := (by simpa only [hw1] using hMLoc :
        Tendsto (fun i => (u i,g i)) l (𝓝 ((1:ℝ),0))).eventually hRadial
      simp only [ite_eq_right hSub,ite_eq_left hCrit]
      filter_upwards [hMLoc.eventually hLocal,hRadialAt,hGeom,hValid] with i hi hRad hG hV
      have h := hi _ hV.2
      rw [hChart i] at h
      have hR := hRad hG.1.le hG.2.1
      change diagonalCurvature c w+
        (1-η)*(anchorScaleCoefficient c w+radialScaleCoefficient c 1)*(g i)^2 ≤ _
      rw [hw1]
      rw [hw1] at h
      nlinarith only [h,hR]
    · simp only [ite_eq_right hSub,ite_eq_right hCrit,add_zero]
      filter_upwards [hMLoc.eventually hLocal,hGeom,hValid] with i hi hG hV
      have h := hi _ hV.2
      rw [hChart i] at h
      have hR : diagonalCurvature c w ≤ diagonalCurvature c (u i) := by
        by_cases he : u i = w
        · rw [he]
        · exact ((diagonalCurvature_unique_minimum hc hr hRoot).2 (u i) hG.2.2 he).le
      linarith only [h,hR]


private noncomputable def weakGapTrial (m drift k t : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((m-drift*t-k*t,m-drift*t+k*t), antiDirection)

private theorem weakGapTrial_geometry {m drift k : ℝ} (hm : m ∈ Ioc 0 1) (hk : 0 < k)
    (hBoundary : m < 1 ∨ k ≤ drift) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      weakGapTrial m drift k t ∈ cappedUnitDirections ∧
      m/2 ≤ (weakGapTrial m drift k t).1.1 := by
  have hU : Tendsto (fun t : ℝ => m-drift*t-k*t) (𝓝[>] 0) (𝓝 m) := by
    have h : Continuous (fun t : ℝ => m-drift*t-k*t) := by fun_prop
    simpa using (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ => m-drift*t-k*t) (𝓝[>] 0) (𝓝 (m-drift*0-k*0)))
  have hV : ∀ᶠ t in 𝓝[>] (0 : ℝ), m-drift*t+k*t ≤ 1 := by
    rcases hBoundary with hi | hdrift
    · have h : Continuous (fun t : ℝ => m-drift*t+k*t) := by fun_prop
      have h' : Tendsto (fun t : ℝ => m-drift*t+k*t) (𝓝[>] 0) (𝓝 m) := by
        simpa using (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
          Tendsto (fun t : ℝ => m-drift*t+k*t) (𝓝[>] 0) (𝓝 (m-drift*0+k*0)))
      exact (h'.eventually (Iio_mem_nhds hi)).mono fun t ht => ht.le
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      nlinarith only [mul_nonneg (sub_nonneg.mpr hdrift) ht.le,hm.2]
  have hHalf : m/2 < m := by linarith only [hm.1]
  filter_upwards [hU.eventually (Ioi_mem_nhds hHalf),
    self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hV] with t hLow ht hHigh
  have ht' := mul_pos hk ht
  refine ⟨?_,hLow.le⟩
  refine ⟨⟨?_,?_,hHigh⟩,antiDirection_unit⟩
  · change 0 < m-drift*t-k*t
    linarith only [hm.1,hLow]
  · change m-drift*t-k*t < m-drift*t+k*t
    linarith only [ht']

private theorem weakGapTrial_loc {m drift k : ℝ} :
    Tendsto (fun t => ((weakGapTrial m drift k t).1,
        (weakGapTrial m drift k t).2.1+(weakGapTrial m drift k t).2.2))
      (𝓝[>] 0) (𝓝 ((m,m),0)) := by
  have h : Continuous (fun t : ℝ => ((weakGapTrial m drift k t).1,
      (weakGapTrial m drift k t).2.1+(weakGapTrial m drift k t).2.2)) := by
    simp only [weakGapTrial]
    fun_prop
  have h' := (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa [weakGapTrial,antiDirection_sum] using h'

private theorem weakGapTrial_regularized_gap {c m drift k : ℝ}
    (hc : c ∈ Ioo 0 1) (hm : m ∈ Ioc 0 1) (hk : 0 < k)
    (hBoundary : m < 1 ∨ k ≤ drift) {share : ℝ → ℝ}
    (hShare : ∀ᶠ t in 𝓝[>] (0 : ℝ), share t ∈ Icc 0 1) :
    let q := weakGapTrial m drift k
    Tendsto (fun t => (k*t)^3*
      (share t*lineHessian (normalizeCost 0 1 0 c) (q t).1 (q t).2 +
        (1-share t)*lineHessian (normalizeCost 0 0 1 c) (q t).1 (q t).2))
      (𝓝[>] 0) (𝓝 (leadingGap c m)) := by
  let q := weakGapTrial m drift k
  have hG := weakGapTrial_geometry hm hk hBoundary
  have hK : ∀ᶠ t in 𝓝[>] (0 : ℝ), q t ∈ anchorCompactDirections (m/2) := by
    filter_upwards [hG] with t h
    exact ⟨h.2, h.1.1.2.1.le, h.1.1.2.2,h.1.2⟩
  have hSep : ∀ᶠ t in 𝓝[>] (0 : ℝ), (q t).1.1 < (q t).1.2 :=
    hG.mono fun _ h => h.1.1.2.1
  have h := fixed_cap_regularized_gap_mixtures hc hm (div_pos hm.1 (by norm_num)) hK hSep
    weakGapTrial_loc share hShare
  have hGap (t : ℝ) : halfGap (q t).1 = k*t := by unfold q weakGapTrial halfGap; dsimp only; ring
  simpa only [hGap] using h


private theorem weakGapTrial_anchor_expansion {c m drift k : ℝ} (hc : c ∈ Ioo 0 1)
    (hm : m ∈ Ioc 0 1) (hk : 0 < k) (hBoundary : m < 1 ∨ k ≤ drift) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      lineHessian (normalizeCost 1 0 0 c) (weakGapTrial m drift k t).1 antiDirection =
        diagonalCurvature c (m-drift*t)+(k*t)^2*gapCoefficient c (m-drift*t) (k*t) := by
  filter_upwards [weakGapTrial_geometry hm hk hBoundary,self_mem_nhdsWithin (s := Ioi (0 : ℝ))]
    with t h ht
  have hU := h.1.1.1
  have hV := h.1.1.2.2
  change 0 < m-drift*t-k*t at hU
  change m-drift*t+k*t ≤ 1 at hV
  have hg : 0 < k*t := mul_pos hk ht
  have hM : 0 < m-drift*t := by linarith
  have hG : |k*t| < m-drift*t := by rw [abs_of_pos hg]; linarith only [hU]
  have hCap : c*(m-drift*t)<1 :=
    (mul_le_of_le_one_right hc.1.le (show m-drift*t≤1 by linarith)).trans_lt hc.2
  exact anchor_trial_exact hM hCap hG

private theorem weakGapTrial_anchor_coefficient {c m drift k : ℝ}
    (hc : c ∈ Ioo 0 1) (hm : m ∈ Ioc 0 1) :
    Tendsto (fun t => gapCoefficient c (m-drift*t) (k*t)) (𝓝[>] 0)
      (𝓝 (anchorScaleCoefficient c m)) := by
  have hX : c*m < 1 := (mul_le_of_le_one_right hc.1.le hm.2).trans_lt hc.2
  have hG := (continuous_quotients_of_entries hm.1 hX).2.2.1
  have hC : Continuous (fun t : ℝ => (m-drift*t,k*t)) := by fun_prop
  have hT : Tendsto (fun t => (m-drift*t,k*t)) (𝓝[>] 0) (𝓝 (m,0)) := by
    simpa using (hC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ => (m-drift*t,k*t)) (𝓝[>] 0) (𝓝 (m-drift*0,k*0)))
  simpa [Function.comp_def,anchorScaleCoefficient,gap_coefficient_at_zero hm.1 hX] using hG.tendsto.comp hT

private theorem weakGapTrial_slope_limit {c k : ℝ} (hc : c ∈ Ioo 0 1) (hk : 0 < k) :
    Tendsto (fun t => (diagonalCurvature c (1-k*t)-diagonalCurvature c 1)/t)
      (𝓝[>] 0) (𝓝 (subcriticalSlope c*k)) := by
  have hCont : Continuous (fun t : ℝ => 1-k*t) := by fun_prop
  have hT : Tendsto (fun t : ℝ => 1-k*t) (𝓝[>] 0) (𝓝 (1:ℝ)) := by
    simpa using (hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ => 1-k*t) (𝓝[>] 0) (𝓝 (1-k*0)))
  have hNE : Tendsto (fun t : ℝ => 1-k*t) (𝓝[>] 0) (𝓝[≠] (1:ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hT,?_⟩
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    change 1-k*t ≠ 1
    have := mul_pos hk ht
    linarith
  have h := ((subcritical_slope_limit hc).comp hNE).mul_const k
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  simp only [Function.comp_apply]
  rw [show 1-(1-k*t)=k*t by ring]
  field_simp [(show 0 < t from ht).ne',hk.ne']


private theorem weakGapTrial_anchor_limit_boundary_linear {c k : ℝ}
    (hc : c ∈ Ioo 0 1) (hk : 0 < k) :
    Tendsto (fun t => (lineHessian (normalizeCost 1 0 0 c) (weakGapTrial 1 k k t).1 antiDirection
      - diagonalCurvature c 1)/t) (𝓝[>] 0) (𝓝 (subcriticalSlope c*k)) := by
  let e := fun t => gapCoefficient c (1-k*t) (k*t)
  have hE : Tendsto e (𝓝[>] 0) (𝓝 (anchorScaleCoefficient c 1)) :=
    weakGapTrial_anchor_coefficient hc ⟨zero_lt_one,le_rfl⟩
  have hT : Tendsto (fun t : ℝ => k^2*t) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => k^2*t) := by fun_prop
    simpa using (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ => k^2*t) (𝓝[>] 0) (𝓝 (k^2*0)))
  have hSum := (weakGapTrial_slope_limit hc hk).add (hT.mul hE)
  simp only [zero_mul,add_zero] at hSum
  refine hSum.congr' ?_
  filter_upwards [weakGapTrial_anchor_expansion hc (m := 1) ⟨zero_lt_one,le_rfl⟩ hk (Or.inr le_rfl),
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hTrial ht
  rw [hTrial]
  dsimp [e]
  field_simp [(show 0 < t from ht).ne']
  ring

private theorem weakGapTrial_anchor_limit_quadratic {c m drift k : ℝ}
    (hc : c ∈ Ioo 0 1) (hm : m ∈ Ioc 0 1) (hk : 0 < k) (hBoundary : m < 1 ∨ k ≤ drift)
    (hRoot : anchorRadialNumerator (c*m)=0) :
    Tendsto (fun t => (lineHessian (normalizeCost 1 0 0 c) (weakGapTrial m drift k t).1 antiDirection
      - diagonalCurvature c m)/t^2) (𝓝[>] 0)
      (𝓝 (drift^2*radialScaleCoefficient c m+k^2*anchorScaleCoefficient c m)) := by
  let e := fun t => gapCoefficient c (m-drift*t) (k*t)
  have hE : Tendsto e (𝓝[>] 0) (𝓝 (anchorScaleCoefficient c m)) :=
    weakGapTrial_anchor_coefficient hc hm
  have hM : Tendsto (fun t : ℝ => m-drift*t) (𝓝[>] 0) (𝓝 m) := by
    have h : Continuous (fun t : ℝ => m-drift*t) := by fun_prop
    simpa using (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ => m-drift*t) (𝓝[>] 0) (𝓝 (m-drift*0)))
  have hX : c*m < 1 := (mul_le_of_le_one_right hc.1.le hm.2).trans_lt hc.2
  have hR : Tendsto (radialCoefficient c (c*m)) (𝓝 m) (𝓝 (radialScaleCoefficient c m)) :=
    (critical_radial_quadratic_coefficient hc.1 hm.1 hX hRoot).2
  have hSum := ((hR.comp hM).const_mul (drift^2)).add (hE.const_mul (k^2))
  refine hSum.congr' ?_
  filter_upwards [weakGapTrial_anchor_expansion hc hm hk hBoundary,
    weakGapTrial_geometry hm hk hBoundary,self_mem_nhdsWithin (s := Ioi (0 : ℝ))]
      with t hTrial hGeom ht
  have hU := hGeom.1.1.1
  have hV := hGeom.1.1.2.2
  change 0 < m-drift*t-k*t at hU
  change m-drift*t+k*t ≤ 1 at hV
  have hg : 0 < k*t := mul_pos hk ht
  have hY : 0 < m-drift*t := by linarith
  have hx' : c*(m-drift*t) < 1 :=
    (mul_le_of_le_one_right hc.1.le (show m-drift*t ≤ 1 by linarith)).trans_lt hc.2
  rw [hTrial]
  have hRad := critical_radial_decomposition hc.1 hm.1 hY hX hx' hRoot
  rw [show diagonalCurvature c (m-drift*t)+(k*t)^2*e t-diagonalCurvature c m =
      (diagonalCurvature c (m-drift*t)-diagonalCurvature c m)+(k*t)^2*e t by ring,hRad]
  simp only [Function.comp_apply,e]
  field_simp [(show 0 < t from ht).ne']
  ring

noncomputable def fixedCapGapOrder (c rho : ℝ) : ℕ :=
  if c < rho then 1 else 2

noncomputable def fixedCapAnchorGain (c rho : ℝ) : ℝ :=
  if c < rho then subcriticalSlope c
  else anchorScaleCoefficient c (min 1 (rho/c)) + if c = rho then radialScaleCoefficient c 1 else 0

private theorem fixedCapAnchorGain_pos {c rho : ℝ} (hc : c ∈ Ioo 0 1)
    (hr : 0 < rho) (hRoot : anchorRadialNumerator rho=0) :
    0 < fixedCapAnchorGain c rho := by
  unfold fixedCapAnchorGain
  split_ifs with hSub hCrit
  · exact subcriticalSlope_pos hc hSub hRoot
  · have hm := (diagonalCurvature_unique_minimum hc hr hRoot).1
    have hX := (mul_le_of_le_one_right hc.1.le hm.2).trans_lt hc.2
    have hK := anchorScaleCoefficient_pos hm.1 hX
    have hR : 0 < radialScaleCoefficient c 1 :=
      (critical_radial_quadratic_coefficient (m := 1) hc.1 zero_lt_one
        (by simpa using hc.2) (by simpa [hCrit] using hRoot)).1
    exact add_pos hK hR
  · rw [add_zero]
    have hm := (diagonalCurvature_unique_minimum hc hr hRoot).1
    exact anchorScaleCoefficient_pos hm.1 ((mul_le_of_le_one_right hc.1.le hm.2).trans_lt hc.2)

private theorem weakGapTrial_anchor_rate {c rho k : ℝ} (hc : c ∈ Ioo 0 1)
    (hr : 0 < rho) (hRoot : anchorRadialNumerator rho=0) (hk : 0 < k) :
    let m := min 1 (rho/c)
    let n := fixedCapGapOrder c rho
    let a := fixedCapAnchorGain c rho
    let drift := if c ≤ rho then k else 0
    Tendsto (fun t => (lineHessian (normalizeCost 1 0 0 c) (weakGapTrial m drift k t).1 antiDirection
      - diagonalCurvature c m)/t^n) (𝓝[>] 0) (𝓝 (a*k^n)) := by
  dsimp only
  by_cases hSub : c < rho
  · have hM := min_eq_left ((one_le_div hc.1).2 hSub.le)
    simpa only [hM, fixedCapGapOrder, fixedCapAnchorGain, ite_eq_left hSub, ite_eq_left hSub.le, pow_one]
      using weakGapTrial_anchor_limit_boundary_linear hc hk
  · have hSuper : rho ≤ c := le_of_not_gt hSub
    let m := min 1 (rho/c)
    have hM := (diagonalCurvature_unique_minimum hc hr hRoot).1
    have hCM : c*m=rho := by dsimp [m]; rw [min_eq_right ((div_le_one hc.1).2 hSuper)]; field_simp [hc.1.ne']
    by_cases he : c = rho
    · have hm : m=1 := min_eq_left ((one_le_div hc.1).2 he.le)
      have hQ := weakGapTrial_anchor_limit_quadratic hc (m := 1) (drift := k)
        ⟨zero_lt_one,le_rfl⟩ hk (Or.inr le_rfl) (by simpa [he] using hRoot)
      have hEq : k^2*radialScaleCoefficient c 1+k^2*anchorScaleCoefficient c 1 =
          (anchorScaleCoefficient c 1+radialScaleCoefficient c 1)*k^2 := by ring
      simpa only [show min 1 (rho/c) = 1 from hm, fixedCapGapOrder, fixedCapAnchorGain,
        ite_eq_right hSub,ite_eq_left he,ite_eq_left he.le,hEq] using hQ
    · have hgt : rho < c := lt_of_le_of_ne hSuper (Ne.symm he)
      have hm : m < 1 := (min_le_right _ _).trans_lt ((div_lt_one hc.1).2 hgt)
      have hQ := weakGapTrial_anchor_limit_quadratic hc (drift := 0) hM hk (Or.inl hm)
        (by rwa [hCM])
      simpa only [fixedCapGapOrder, fixedCapAnchorGain, ite_eq_right hSub, ite_eq_right he,
        ite_eq_right (not_le.mpr hgt),zero_pow (by decide : (2:ℕ)≠0),zero_mul,zero_add,add_zero,
        mul_comm (a := k^2)] using hQ


private theorem fixed_cap_weak_gap_leading_term {c rho k : ℝ} (hc : c ∈ Ioo 0 1)
    (hr : 0 < rho) (hRoot : anchorRadialNumerator rho=0) (hk : 0 < k)
    (share : ℝ → ℝ) (hShare : ∀ᶠ t in 𝓝[>] (0 : ℝ), share t ∈ Icc 0 1)
    (hBalance : 3*leadingGap c (min 1 (rho/c)) =
      (fixedCapGapOrder c rho : ℝ)*fixedCapAnchorGain c rho*k^(fixedCapGapOrder c rho+3)) :
    let m := min 1 (rho/c)
    let n := fixedCapGapOrder c rho
    let a := fixedCapAnchorGain c rho
    let q := diagonalCurvature c m
    let F := fun t (p : (ℝ × ℝ) × (ℝ × ℝ)) =>
      lineHessian (normalizeCost 1 (t^(n+3)*share t) (t^(n+3)*(1-share t)) c) p.1 p.2
    Tendsto (fun t => (sInf (F t '' cappedUnitDirections)-q)/t^n) (𝓝[>] 0)
      (𝓝 ((1+(n:ℝ)/3)*a*k^n)) := by
  intro m n a q F
  let b := leadingGap c m
  let L := (1+(n:ℝ)/3)*a*k^n
  let β := fun t : ℝ => t^(n+3)*share t
  let γ := fun t : ℝ => t^(n+3)*(1-share t)
  let H := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) => lineHessian (normalizeCost 1 0 0 c) p.1 p.2
  let I := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) => lineHessian (normalizeCost 0 1 0 c) p.1 p.2
  let O := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) => lineHessian (normalizeCost 0 0 1 c) p.1 p.2
  let G := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) => halfGap p.1
  let penalty := fun (t : ℝ) p => share t*I p+(1-share t)*O p
  let drift := if c ≤ rho then k else 0
  let trial := weakGapTrial m drift k
  have hC : c ∈ Ioc 0 1 := ⟨hc.1,hc.2.le⟩
  have hm : m ∈ Ioc 0 1 := (diagonalCurvature_unique_minimum hc hr hRoot).1
  have ha : 0 < a := fixedCapAnchorGain_pos hc hr hRoot
  have hx : c*m < 1 := (mul_le_of_le_one_right hc.1.le hm.2).trans_lt hc.2
  have hb : 0 < b := leadingGap_pos hm.1 hx
  have hL : 0 < L := by dsimp [L]; positivity
  have hT : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin (s := Ioi (0 : ℝ))
  have hWeights : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ β t ∧ 0 ≤ γ t := by
    filter_upwards [hT,hShare] with t ht hs
    exact ⟨mul_nonneg (pow_nonneg ht.le _) hs.1, mul_nonneg (pow_nonneg ht.le _) (sub_nonneg.mpr hs.2)⟩
  have hpT : Tendsto (fun t : ℝ => t^(n+3)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => t^(n+3)) := by fun_prop
    simpa only [zero_pow (by omega : n+3≠0)] using
      (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (fun t : ℝ => t^(n+3)) (𝓝[>] 0) (𝓝 ((0:ℝ)^(n+3))))
  have hβ : Tendsto β (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' hpT (hWeights.mono fun _ h => h.1) ?_
    filter_upwards [hT,hShare] with t ht hs
    exact mul_le_of_le_one_right (pow_nonneg ht.le _) hs.2
  have hγ : Tendsto γ (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' hpT (hWeights.mono fun _ h => h.2) ?_
    filter_upwards [hT,hShare] with t ht hs
    exact mul_le_of_le_one_right (pow_nonneg ht.le _) (by linarith [hs.1])
  have hInf : Tendsto (fun t => sInf (F t '' cappedUnitDirections)) (𝓝[>] 0) (𝓝 q) :=
    fixed_cap_weighted_infimum_tendsto hc hRoot hWeights hβ hγ
  have hF (t : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) (hp : p ∈ cappedUnitDirections) :
      F t p = H p+t^(n+3)*penalty t p := by
    change lineHessian (normalizeCost 1 (β t) (γ t) c) p.1 p.2 = _
    rw [hessian_add_weights (α := 1) (β := β t) (γ := γ t) hC hp]
    dsimp [β,γ,H,I,O,penalty]
    ring
  have hBdd : ∀ᶠ t in 𝓝[>] (0 : ℝ), BddBelow (F t '' cappedUnitDirections) := by
    filter_upwards [hWeights] with t ht
    refine ⟨q,?_⟩
    rintro value ⟨p,hp,rfl⟩
    change q ≤ lineHessian (normalizeCost 1 (β t) (γ t) c) p.1 p.2
    rw [hessian_add_weights (α := 1) (β := β t) (γ := γ t) hC hp]
    have hI := fixedCap_inner_hessian_nonneg (β := 1) zero_le_one hC hp
    have hO := fixedCap_outer_hessian_nonneg (γ := 1) zero_le_one hC hp
    exact ((pure_anchor_glb_image hc hRoot).1 ⟨p,hp,rfl⟩).trans
      ((le_add_of_nonneg_right (mul_nonneg ht.1 hI)).trans
        (le_add_of_nonneg_right (mul_nonneg ht.2 hO)))
  have hModel (x : ℝ) (hx' : 0 < x) : L ≤ a*x^n+b/x^3 := by
    by_cases hSub : c < rho
    · have hn : n=1 := if_pos hSub
      have hEq : 3*b=a*k^4 := by
        change 3*b=(n:ℝ)*a*k^(n+3) at hBalance
        simpa [hn] using hBalance
      dsimp only [L]
      rw [hn]
      convert (linear_profile_minimum ha hk hEq x hx').1 using 1 <;> norm_num <;> ring
    · have hn : n=2 := if_neg hSub
      have hEq : 3*b=2*a*k^5 := by
        change 3*b=(n:ℝ)*a*k^(n+3) at hBalance
        simpa [hn] using hBalance
      dsimp only [L]
      rw [hn]
      convert (quadratic_profile_minimum ha hk hEq x hx').1 using 1 <;> norm_num <;> ring
  have hBoundary : m < 1 ∨ k ≤ drift := by
    by_cases hle : c ≤ rho
    · exact Or.inr (by simp [drift,hle])
    · exact Or.inl ((min_le_right _ _).trans_lt ((div_lt_one hc.1).2 (lt_of_not_ge hle)))
  have hTrial : ∀ᶠ t in 𝓝[>] (0 : ℝ), trial t ∈ cappedUnitDirections :=
    (weakGapTrial_geometry hm hk hBoundary).mono fun _ h => h.1
  have hTrialA : Tendsto (fun t => (H (trial t)-q)/t^n) (𝓝[>] 0) (𝓝 (a*k^n)) :=
    weakGapTrial_anchor_rate hc hr hRoot hk
  have hTrialB : Tendsto (fun t => (k*t)^3*penalty t (trial t)) (𝓝[>] 0) (𝓝 b) :=
    weakGapTrial_regularized_gap hc hm hk hBoundary hShare
  have hValue : a*k^n+b/k^3 = L := by
    change 3*b=(n:ℝ)*a*k^(n+3) at hBalance
    rw [pow_add] at hBalance
    dsimp only [L]
    field_simp [hk.ne']
    linear_combination hBalance
  have hUp : Tendsto (fun t => (F t (trial t)-q)/t^n) (𝓝[>] 0) (𝓝 L) := by
    rw [← hValue]
    refine (combine_regularized_trial hk hT hTrialA hTrialB).congr' ?_
    filter_upwards [hTrial] with t ht
    rw [hF t (trial t) ht]
  apply two_term_model_scaled_infimum feasible_nonempty F G q L a b n hL hModel hBdd hInf
    trial hTrial hUp
  intro path hPath hPathValue
  have hLoc : Tendsto (fun t => ((path t).1,(path t).2.1+(path t).2.2)) (𝓝[>] 0)
      (𝓝 ((m,m),0)) := fixed_cap_weighted_level_localization hc hr hRoot hPath hWeights hPathValue
  have hLocU : Tendsto (fun t => (path t).1.1) (𝓝[>] 0) (𝓝 m) :=
    (by fun_prop : Continuous (fun z : (ℝ × ℝ) × ℝ => z.1.1)).continuousAt.tendsto.comp hLoc
  have hHalf : m/2 < m := by linarith [hm.1]
  have hK : ∀ᶠ t in 𝓝[>] (0 : ℝ), path t ∈ anchorCompactDirections (m/2) := by
    filter_upwards [hLocU.eventually (Ioi_mem_nhds hHalf),hPath] with t hU hp
    exact ⟨hU.le,hp.1.2.1.le,hp.1.2.2,hp.2⟩
  have hSep : ∀ᶠ t in 𝓝[>] (0 : ℝ), (path t).1.1 < (path t).1.2 :=
    hPath.mono fun _ h => h.1.2.1
  have hg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < G (path t) :=
    hSep.mono fun _ h => div_pos (sub_pos.mpr h) (by norm_num)
  have hPenalty : Tendsto (fun t => (G (path t))^3*penalty t (path t)) (𝓝[>] 0) (𝓝 b) :=
    fixed_cap_regularized_gap_mixtures hc hm (div_pos hm.1 (by norm_num)) hK hSep hLoc share hShare
  have hAnchor : ∀ η > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      q+(1-η)*a*(G (path t))^n ≤ H (path t) :=
    fixed_cap_local_anchor_gain hc hr hRoot hPath hLoc
  have h := combine_regularized_lower (scale := id) hb hg (hT.mono fun _ ht => ht.le) hAnchor hPenalty
  intro η hη
  filter_upwards [h η hη,hPath] with t ht hp
  rwa [hF t (path t) hp]


/-- The sharp curvature correction as the sum of the gap weights tends to zero. -/
theorem fixed_cap_weak_gap_asymptotic :
    let readCurvature := fun weights : ℝ × ℝ × ℝ =>
      sInf ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        lineHessian (normalizeCost 1 weights.1 weights.2.1 weights.2.2) p.1 p.2)
        '' cappedUnitDirections)
    ∀ {c : ℝ}, c ∈ Ioo 0 1 →
      ∀ share : ℝ → ℝ, (∀ᶠ ε in 𝓝[>] (0 : ℝ), share ε ∈ Icc 0 1) →
    ∃ rho ∈ Ioo (82224 / 100000 : ℝ) (82225 / 100000), anchorRadialNumerator rho = 0 ∧
      let m := min 1 (rho / c)
      let n := fixedCapGapOrder c rho
      let a := fixedCapAnchorGain c rho
      let b := leadingGap c m
      let k := (3 * b / ((n : ℝ) * a)) ^ (((n + 3 : ℕ) : ℝ)⁻¹)
      Tendsto (fun ε =>
        (readCurvature (ε * share ε, ε * (1 - share ε), c) - diagonalCurvature c m) /
            ε ^ ((n : ℝ) / ((n + 3 : ℕ) : ℝ)))
        (𝓝[>] 0) (𝓝 ((1 + (n : ℝ) / 3) * a * k ^ n)) := by
  intro readCurvature c hc share hShare
  obtain ⟨rho, hRho, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  refine ⟨rho, hRho, hRoot, ?_⟩
  intro m n a b k
  have hr : 0 < rho := (by norm_num : (0 : ℝ) < 82224 / 100000).trans hRho.1
  have hm : m ∈ Ioc 0 1 := (diagonalCurvature_unique_minimum hc hr hRoot).1
  have ha : 0 < a := fixedCapAnchorGain_pos hc hr hRoot
  have hb : 0 < b :=
    leadingGap_pos hm.1 ((mul_le_of_le_one_right hc.1.le hm.2).trans_lt hc.2)
  have hn : 0 < n := by dsimp [n, fixedCapGapOrder]; split_ifs <;> decide
  have hnReal : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN : (n + 3 : ℕ) ≠ 0 := by omega
  let power : ℝ := (((n + 3 : ℕ) : ℝ)⁻¹)
  have hPower : 0 < power := by dsimp [power]; positivity
  have hRatio : 0 < 3 * b / ((n : ℝ) * a) := by positivity
  have hk : 0 < k := Real.rpow_pos_of_pos hRatio _
  have hBalance : 3 * b = (n : ℝ) * a * k ^ (n + 3) := by
    change 3 * b = (n : ℝ) * a * ((3 * b / ((n : ℝ) * a)) ^ power) ^ (n + 3)
    rw [Real.rpow_inv_natCast_pow hRatio.le hN]
    field_simp [hnReal.ne', ha.ne']
  have hT : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hPow : Tendsto (fun t : ℝ => t ^ (n + 3)) (𝓝[>] 0) (𝓝[>] 0) := by
    have hCont : Continuous (fun t : ℝ => t ^ (n + 3)) := by fun_prop
    refine tendsto_nhdsWithin_iff.2 ⟨?_,hT.mono fun _ ht => pow_pos ht _⟩
    simpa only [zero_pow hN] using
      (hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (fun t : ℝ => t ^ (n + 3)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (n + 3))))
  have hRootT : Tendsto (fun ε : ℝ => ε ^ power) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,hT.mono fun _ ht => Real.rpow_pos_of_pos ht _⟩
    have hAt := Real.continuousAt_rpow_const 0 power (Or.inr hPower.le)
    simpa only [Real.zero_rpow hPower.ne'] using hAt.tendsto.mono_left nhdsWithin_le_nhds
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), share (t ^ (n + 3)) ∈ Icc 0 1 := hPow.eventually hShare
  have h := (fixed_cap_weak_gap_leading_term hc hr hRoot hk
    (fun t => share (t ^ (n + 3))) hs hBalance).comp hRootT
  refine h.congr' ?_
  filter_upwards [hT] with ε hε
  have hP := Real.rpow_inv_natCast_pow hε.le hN
  have hD : (ε ^ power) ^ n = ε ^ ((n : ℝ) / ((n + 3 : ℕ) : ℝ)) := by
    rw [← Real.rpow_mul_natCast hε.le]
    congr 1
    simp [power, div_eq_mul_inv, mul_comm]
  simp only [readCurvature, Function.comp_apply]
  rw [show (ε ^ power) ^ (n + 3) = ε from hP, hD]

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
