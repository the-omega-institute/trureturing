/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/Pointwise
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite-offset moving-cap pointwise estimates in the mean and gap coordinates. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.Anchor
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.Gap

/-! The scaled local Hessian lower bound for moving caps at the radial threshold. -/

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap

open Set Filter Topology
open FixedCapAnchorRadial WeightedCappedLimit FixedCapWeakGap

noncomputable def capMean (p : (ℝ × ℝ) × (ℝ × ℝ)) := (p.1.1+p.1.2)/2
noncomputable def capGap (p : (ℝ × ℝ) × (ℝ × ℝ)) := halfGap p.1
noncomputable def capBaseline (rho c : ℝ) := diagonalCurvature c (min 1 (rho/c))

set_option maxHeartbeats 800000 in
-- The continuity proof expands the radial rational function.
theorem cap_baseline_limit {ι : Type*} {l : Filter ι}
    {rho : ℝ} (hRho : rho ∈ Ioo 0 1) {c : ι → ℝ} (hCap : Tendsto c l (𝓝 rho)) :
    Tendsto (fun i => capBaseline rho (c i)) l (𝓝 (diagonalCurvature rho 1)) := by
  have hBase : Tendsto (fun i => min (1 : ℝ) (rho/c i)) l (𝓝 1) := by
    simpa [hRho.1.ne'] using (tendsto_const_nhds (x := (1 : ℝ))).min
      ((tendsto_const_nhds (x := rho)).div hCap hRho.1.ne')
  have hC : ContinuousAt (fun p : ℝ × ℝ => diagonalCurvature p.1 p.2) (rho,1) := by
    unfold diagonalCurvature
    fun_prop (disch := first | positivity | simp [(sub_pos.mpr hRho.2).ne'])
  exact hC.tendsto.comp (hCap.prodMk_nhds hBase)

/-- Below the radial threshold, the mean-one baseline bounds the pure anchor Hessian,
which in turn bounds the Hessian with nonnegative gap weights. -/
theorem subcritical_baseline_and_hessian_bounds :
    let hessian (input : ℝ × ℝ × ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) :=
      lineHessian (normalizeCost 1 input.1 input.2.1 input.2.2.1) input.2.2.2.1 input.2.2.2.2
    ∀ {ι : Type*} {l : Filter ι} {rho : ℝ}, rho ∈ Ioo 0 1 →
    anchorRadialNumerator rho = 0 →
    ∀ {cap eps share : ι → ℝ}, Tendsto cap l (𝓝 rho) →
    (∀ᶠ i in l, cap i ∈ Ioo 0 rho) → (∀ᶠ i in l, 0 ≤ eps i) →
    (∀ᶠ i in l, share i ∈ Icc 0 1) →
    Tendsto (fun i => diagonalCurvature (cap i) 1) l (𝓝 (diagonalCurvature rho 1)) ∧
    (∀ᶠ i in l, ∀ p ∈ cappedUnitDirections,
      diagonalCurvature (cap i) 1 ≤ hessian (0,0,cap i,p) ∧
      hessian (0,0,cap i,p) ≤ hessian (eps i*share i,eps i*(1-share i),cap i,p)) := by
  intro hessian ι l rho hr hRoot cap eps share hc hCap hEps hShare
  have hMean : ∀ᶠ i in l, min 1 (rho/cap i) = 1 :=
    hCap.mono fun _ hi => min_eq_left ((one_le_div hi.1).2 hi.2.le)
  refine ⟨(cap_baseline_limit hr hc).congr' (hMean.mono fun i hi => by
    simp only [capBaseline, hi]), ?_⟩
  filter_upwards [hCap, hEps, hShare, hMean] with i hci hei hsi hmi p hp
  have hci' : cap i ∈ Ioo 0 1 := ⟨hci.1, hci.2.trans hr.2⟩
  have hci'' : cap i ∈ Ioc 0 1 := ⟨hci.1, hci'.2.le⟩
  have hAnchor := (pure_anchor_glb_image hci' hRoot).1 ⟨p, hp, rfl⟩
  rw [hmi] at hAnchor
  refine ⟨hAnchor, ?_⟩
  dsimp only [hessian, Prod.fst, Prod.snd]
  rw [hessian_add_weights (α := 1) (β := eps i*share i) (γ := eps i*(1-share i)) hci'' hp]
  have hInner := fixedCap_inner_hessian_nonneg (β := 1) zero_le_one hci'' hp
  have hOuter := fixedCap_outer_hessian_nonneg (γ := 1) zero_le_one hci'' hp
  exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hei hsi.1) hInner)).trans
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hei (sub_nonneg.mpr hsi.2)) hOuter))

theorem chart_of_two_depths (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    (capMean p-capGap p, capMean p+capGap p) = p.1 := by
  apply Prod.ext <;> simp [capMean,capGap,halfGap] <;> ring

theorem chart_limit {ι : Type*} {l : Filter ι} {cap : ι → ℝ}
    {rho : ℝ} (hc : Tendsto cap l (𝓝 rho))
    {p : ι → (ℝ × ℝ) × (ℝ × ℝ)}
    (hp : Tendsto (fun i => (p i).1) l (𝓝 ((1 : ℝ), 1))) :
    Tendsto (fun i => (cap i,capMean (p i),capGap (p i))) l (𝓝 (rho,1,0)) := by
  have hM : Tendsto (fun i => capMean (p i)) l (𝓝 1) := by
    simpa [capMean] using (hp.fst_nhds.add hp.snd_nhds).div_const 2
  have hG : Tendsto (fun i => capGap (p i)) l (𝓝 0) := by
    simpa [capGap,halfGap] using (hp.snd_nhds.sub hp.fst_nhds).div_const 2
  exact hc.prodMk_nhds (hM.prodMk_nhds hG)

set_option maxHeartbeats 900000 in
/-- A common pointwise lower estimate retains both depth coordinates. -/
theorem pointwise_lower_of_clipped_offset_limit :
    let hessian (input : ℝ × ℝ × ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) :=
      lineHessian (normalizeCost 1 input.1 input.2.1 input.2.2.1) input.2.2.2.1 input.2.2.2.2
    ∀ {rho clippedOffset : ℝ}, rho ∈ Ioo 0 1 → anchorRadialNumerator rho = 0 →
    ∀ {cap : ℝ → ℝ}, Tendsto cap (𝓝[>] 0) (𝓝 rho) →
    Tendsto (fun t : ℝ => max 0 (-((1-rho/cap t)/t))) (𝓝[>] 0) (𝓝 clippedOffset) →
    ∀ {p : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}, (∀ᶠ t in 𝓝[>] 0, p t ∈ cappedUnitDirections) →
    Tendsto (fun t => ((p t).1,(p t).2.1+(p t).2.2)) (𝓝[>] 0) (𝓝 (((1 : ℝ), 1),0)) →
    ∀ {share : ℝ → ℝ}, (∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1) →
    let A := anchorScaleCoefficient rho 1
    let b := leadingGap rho 1
    let D := radialScaleCoefficient rho 1
    let W (t : ℝ) := (1-rho/cap t)/t
    let y (t : ℝ) := capGap (p t)/t
    let r (t : ℝ) := (1-capMean (p t))/t
    ∃ B D' C : ℝ → ℝ,
      Tendsto B (𝓝[>] 0) (𝓝 b) ∧ Tendsto D' (𝓝[>] 0) (𝓝 D) ∧
      Tendsto C (𝓝[>] 0) (𝓝 (D*clippedOffset^2)) ∧
      (∀ᶠ t in 𝓝[>] 0, 0 < y t ∧ y t ≤ r t) ∧
      ∀ K < A, ∀ᶠ t in 𝓝[>] 0,
        K*(y t)^2+B t/(y t)^3+D' t*(r t-W t)^2-C t ≤
          (hessian (t^5*share t,t^5*(1-share t),cap t,p t) - capBaseline rho (cap t))/t^2 := by
  intro hessian rho clippedOffset hr hRoot cap hc hClipped p hp hLoc share hShare A b D W y r
  let m (t : ℝ) := capMean (p t)
  let g (t : ℝ) := capGap (p t)
  let mBase (t : ℝ) := min 1 (rho/cap t)
  let penalty (t : ℝ) :=
    share t*lineHessian (normalizeCost 0 1 0 (cap t)) (p t).1 (p t).2 +
    (1-share t)*lineHessian (normalizeCost 0 0 1 (cap t)) (p t).1 (p t).2
  let B (t : ℝ) := (g t)^3 * penalty t
  let D' (t : ℝ) := FixedCapWeakGap.radialCoefficient (cap t) rho (m t)
  let C (t : ℝ) := FixedCapWeakGap.radialCoefficient (cap t) rho (mBase t) * (max 0 (-W t))^2
  let C0 := D*clippedOffset^2
  have hChart := chart_limit hc hLoc.fst_nhds
  have hJoint : Tendsto (fun q : ℝ × ℝ => FixedCapWeakGap.radialCoefficient q.1 rho q.2)
      (𝓝 (rho,1)) (𝓝 D) := by
    simpa [D,radialScaleCoefficient] using cap_radial_coefficient_limit hr hRoot
  have hMean : Tendsto m (𝓝[>] 0) (𝓝 1) := hChart.snd_nhds.fst_nhds
  have hPair : Tendsto (fun t => (cap t,m t)) (𝓝[>] 0) (𝓝 (rho,1)) :=
    hc.prodMk_nhds hMean
  have hD' : Tendsto D' (𝓝[>] 0) (𝓝 D) := by
    simpa only [D', Function.comp_def] using hJoint.comp hPair
  have hBase : Tendsto mBase (𝓝[>] 0) (𝓝 1) := by
    simpa [mBase,hr.1.ne'] using (tendsto_const_nhds (x := (1 : ℝ))).min
      ((tendsto_const_nhds (x := rho)).div hc hr.1.ne')
  have hBasePair : Tendsto (fun t => (cap t,mBase t)) (𝓝[>] 0) (𝓝 (rho,1)) :=
    hc.prodMk_nhds hBase
  have hBaseCoeff : Tendsto (fun t => FixedCapWeakGap.radialCoefficient (cap t) rho (mBase t))
      (𝓝[>] 0) (𝓝 D) := by
    simpa only [Function.comp_def] using hJoint.comp hBasePair
  have hC : Tendsto C (𝓝[>] 0) (𝓝 C0) := hBaseCoeff.mul (hClipped.pow 2)
  have hB : Tendsto B (𝓝[>] 0) (𝓝 b) :=
    moving_cap_regularized_gap_mixtures hr hc hp hLoc share hShare
  refine ⟨B,D',C,hB,hD',hC,?_,?_⟩
  · filter_upwards [hp,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hpt ht
    have ht0 : 0 < t := ht
    have huv := hpt.1.2.1
    have hv := hpt.1.2.2
    constructor
    · exact div_pos (by dsimp [capGap,halfGap]; linarith only [huv]) ht0
    · exact div_le_div_of_nonneg_right
        (by dsimp [capGap,capMean,halfGap]; linarith only [hv]) ht0.le
  intro K hK
  have hSchur := hChart.eventually (moving_anchor_schur hr hRoot
    (show K < (30*rho^2-33*rho+36)/(1-rho) by simpa [A,anchorScaleCoefficient] using hK))
  have hCaps := hc.eventually (Ioo_mem_nhds hr.1 hr.2)
  filter_upwards [hCaps,hp,hSchur,self_mem_nhdsWithin (s := Ioi (0 : ℝ))]
    with t hct hpt hSt ht
  change 0 < t at ht
  have hu : 0 < (p t).1.1 := hpt.1.1
  have huv : (p t).1.1 < (p t).1.2 := hpt.1.2.1
  have hv : (p t).1.2 ≤ 1 := hpt.1.2.2
  have hg : 0 < g t := by dsimp [g,capGap,halfGap]; linarith only [huv]
  have hm : 0 < m t := by dsimp [m,capMean]; linarith only [hu,huv]
  have hm1 : m t ≤ 1 := by dsimp [m,capMean]; linarith only [huv,hv]
  have hx := (mul_le_of_le_one_right hct.1.le hm1).trans_lt hct.2
  have hAexact := hSt (p t).2 hpt.2
  rw [show (m t-g t,m t+g t) = (p t).1 from chart_of_two_depths _] at hAexact
  have hRexact := moving_radial_identity hct.1 hr hRoot ht hm hx
  change (diagonalCurvature (cap t) (m t)-capBaseline rho (cap t))/t^2 =
    D' t*((1-m t)/t-W t)^2-C t at hRexact
  have hGexact : K*(g t)^2/t^2 = K*(g t/t)^2 := by rw [div_pow,mul_div_assoc]
  have hPexact : t^5*penalty t/t^2 = B t/(g t/t)^3 := by
    dsimp [B]
    rw [div_pow]
    field_simp [ht.ne',hg.ne']
  have hSplit := hessian_add_weights (α := 1) (β := t^5*share t) (γ := t^5*(1-share t))
    (show cap t ∈ Ioc 0 1 from ⟨hct.1,hct.2.le⟩) hpt
  dsimp only [hessian, Prod.fst, Prod.snd]
  rw [hSplit]
  have hAs := div_le_div_of_nonneg_right hAexact (sq_nonneg t)
  rw [add_div,hGexact] at hAs
  have hRewrite :
      (lineHessian (normalizeCost 1 0 0 (cap t)) (p t).1 (p t).2 +
          t^5*share t * lineHessian (normalizeCost 0 1 0 (cap t)) (p t).1 (p t).2 +
          t^5*(1-share t) * lineHessian (normalizeCost 0 0 1 (cap t)) (p t).1 (p t).2 -
          capBaseline rho (cap t))/t^2 =
      lineHessian (normalizeCost 1 0 0 (cap t)) (p t).1 (p t).2/t^2 -
        capBaseline rho (cap t)/t^2 + B t/(g t/t)^3 := by
    rw [← hPexact]
    dsimp [penalty]
    ring
  rw [hRewrite]
  rw [sub_div] at hRexact
  change K*(g t/t)^2+B t/(g t/t)^3+D' t*((1-m t)/t-W t)^2-C t ≤ _
  linarith only [hRexact,hAs]

theorem moving_cap_pointwise_lower {rho w : ℝ} (hr : rho ∈ Ioo 0 1)
    (hRoot : anchorRadialNumerator rho = 0) {cap : ℝ → ℝ}
    (hc : Tendsto cap (𝓝[>] 0) (𝓝 rho))
    (hw : Tendsto (fun t : ℝ => (1-rho/cap t)/t) (𝓝[>] 0) (𝓝 w))
    {p : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}
    (hp : ∀ᶠ t in 𝓝[>] 0, p t ∈ cappedUnitDirections)
    (hLoc : Tendsto (fun t => ((p t).1,(p t).2.1+(p t).2.2))
      (𝓝[>] 0) (𝓝 (((1 : ℝ), 1),0)))
    {share : ℝ → ℝ} (hShare : ∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1) :
    let A := anchorScaleCoefficient rho 1
    let b := leadingGap rho 1
    let D := radialScaleCoefficient rho 1
    let W (t : ℝ) := (1-rho/cap t)/t
    let y (t : ℝ) := capGap (p t)/t
    let r (t : ℝ) := (1-capMean (p t))/t
    ∃ B D' C : ℝ → ℝ,
      Tendsto B (𝓝[>] 0) (𝓝 b) ∧ Tendsto D' (𝓝[>] 0) (𝓝 D) ∧
      Tendsto C (𝓝[>] 0) (𝓝 (D*(max 0 (-w))^2)) ∧
      (∀ᶠ t in 𝓝[>] 0, 0 < y t ∧ y t ≤ r t) ∧
      ∀ K < A, ∀ᶠ t in 𝓝[>] 0,
        K*(y t)^2+B t/(y t)^3+D' t*(r t-W t)^2-C t ≤
          (lineHessian (normalizeCost 1 (t^5*share t) (t^5*(1-share t)) (cap t)) (p t).1 (p t).2 -
            capBaseline rho (cap t))/t^2 := by
  have hClipped : Tendsto (fun t : ℝ => max 0 (-((1-rho/cap t)/t)))
      (𝓝[>] 0) (𝓝 (max 0 (-w))) :=
    (tendsto_const_nhds (x := (0 : ℝ))).max hw.neg
  exact pointwise_lower_of_clipped_offset_limit hr hRoot hc hClipped hp hLoc hShare

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
