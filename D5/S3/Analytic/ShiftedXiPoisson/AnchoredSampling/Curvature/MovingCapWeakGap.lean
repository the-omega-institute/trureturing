/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Weak-gap curvature asymptotics across a moving cap at the radial threshold. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.Anchor
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.Gap
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.Profile

/-! Optimal normalized curvature as the cap approaches the radial threshold. -/

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial WeightedCappedLimit FixedCapWeakGap
open private anchorScaleCoefficient radialScaleCoefficient anchorScaleCoefficient_pos
  leadingGap_pos from D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
open private antiDirection antiDirection_unit antiDirection_sum anchor_trial_exact gapCoefficient
  gap_coefficient_at_zero radialCoefficient from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Anchor
open private pure_anchor_glb_image fixedCap_inner_hessian_nonneg fixedCap_outer_hessian_nonneg
  feasible_nonempty hessian_add_weights from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Localization
open private scaled_infimum_of_recovery_and_local_lower from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Profile
open private halfGap from D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Gap
open private moving_cap_regularized_gap_mixtures from D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.Gap
open private cap_radial_coefficient_limit moving_radial_identity moving_anchor_schur
  moving_anchor_localization from D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.Anchor
open private crossoverProfile crossoverProfile_bddBelow crossover_lower from D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.Profile

private noncomputable def capMean (p : (ℝ × ℝ) × (ℝ × ℝ)) := (p.1.1+p.1.2)/2
private noncomputable def capGap (p : (ℝ × ℝ) × (ℝ × ℝ)) := halfGap p.1
private noncomputable def capBaseline (rho c : ℝ) := diagonalCurvature c (min 1 (rho/c))

set_option maxHeartbeats 800000 in
-- The continuity proof expands the radial rational function.
private theorem cap_baseline_limit {ι : Type*} {l : Filter ι}
    {rho : ℝ} (hRho : rho ∈ Ioo 0 1) {c : ι → ℝ} (hCap : Tendsto c l (𝓝 rho)) :
    Tendsto (fun i => capBaseline rho (c i)) l (𝓝 (diagonalCurvature rho 1)) := by
  have hBase : Tendsto (fun i => min (1 : ℝ) (rho/c i)) l (𝓝 1) := by
    simpa [hRho.1.ne'] using (tendsto_const_nhds (x := (1 : ℝ))).min
      ((tendsto_const_nhds (x := rho)).div hCap hRho.1.ne')
  have hC : ContinuousAt (fun p : ℝ × ℝ => diagonalCurvature p.1 p.2) (rho,1) := by
    unfold diagonalCurvature
    fun_prop (disch := first | positivity | simp [(sub_pos.mpr hRho.2).ne'])
  exact hC.tendsto.comp (hCap.prodMk_nhds hBase)

private noncomputable def movingTrial (y w t : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((1-t*max y w-t*y,1-t*max y w+t*y), antiDirection)

private theorem moving_trial_geometry {y w : ℝ} (hy : 0 < y)
    {W : ℝ → ℝ} (hw : Tendsto W (𝓝[>] 0) (𝓝 w)) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), movingTrial y (W t) t ∈ cappedUnitDirections) ∧
    Tendsto (fun t => ((movingTrial y (W t) t).1,
      (movingTrial y (W t) t).2.1+(movingTrial y (W t) t).2.2))
      (𝓝[>] 0) (𝓝 (((1 : ℝ), 1),0)) := by
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hM : Tendsto (fun t : ℝ => 1-t*max y (W t)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (hT.mul ((tendsto_const_nhds (x := y)).max hw))
  have hu : Tendsto (fun t : ℝ => 1-t*max y (W t)-t*y) (𝓝[>] 0) (𝓝 1) := by
    simpa using hM.sub (hT.mul_const y)
  have hv : Tendsto (fun t : ℝ => 1-t*max y (W t)+t*y) (𝓝[>] 0) (𝓝 1) := by
    simpa using hM.add (hT.mul_const y)
  constructor
  · filter_upwards [hu.eventually (Ioi_mem_nhds zero_lt_one),
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht'
    refine ⟨⟨ht,?_,?_⟩,antiDirection_unit⟩
    · change 1-t*max y (W t)-t*y < 1-t*max y (W t)+t*y
      linarith only [mul_pos ht' hy]
    · change 1-t*max y (W t)+t*y ≤ 1
      linarith only [mul_le_mul_of_nonneg_left (le_max_left y (W t)) ht'.le]
  · simpa only [movingTrial,antiDirection_sum] using
      (hu.prodMk_nhds hv).prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))

private theorem chart_of_two_depths (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    (capMean p-capGap p, capMean p+capGap p) = p.1 := by
  apply Prod.ext <;> simp [capMean,capGap,halfGap] <;> ring

private theorem chart_limit {ι : Type*} {l : Filter ι} {cap : ι → ℝ}
    {rho : ℝ} (hc : Tendsto cap l (𝓝 rho))
    {p : ι → (ℝ × ℝ) × (ℝ × ℝ)}
    (hp : Tendsto (fun i => (p i).1) l (𝓝 ((1 : ℝ), 1))) :
    Tendsto (fun i => (cap i,capMean (p i),capGap (p i))) l (𝓝 (rho,1,0)) := by
  have hM : Tendsto (fun i => capMean (p i)) l (𝓝 1) := by
    simpa [capMean] using (hp.fst_nhds.add hp.snd_nhds).div_const 2
  have hG : Tendsto (fun i => capGap (p i)) l (𝓝 0) := by
    simpa [capGap,halfGap] using (hp.snd_nhds.sub hp.fst_nhds).div_const 2
  exact hc.prodMk_nhds (hM.prodMk_nhds hG)

private theorem sInf_sub_const {X : Type*} {S : Set X} {f : X → ℝ}
    (hS : S.Nonempty) (hb : BddBelow (f '' S)) (a : ℝ) :
    sInf ((fun x => f x-a) '' S) = sInf (f '' S)-a := by
  have h : (fun x => f x-a) '' S = (fun x : ℝ => x + (-a)) '' (f '' S) := by
    rw [image_image]
    simp [sub_eq_add_neg]
  rw [h]
  change sInf ((⇑(OrderIso.addRight (-a))) '' (f '' S)) = (OrderIso.addRight (-a)) (sInf (f '' S))
  exact ((OrderIso.addRight (-a)).map_csInf' (hS.image f) hb).symm

set_option maxHeartbeats 1200000 in
-- The lower bound combines several composed limits and scales the Hessian terms.
private theorem moving_cap_lower {rho w : ℝ} (hr : rho ∈ Ioo 0 1)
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
    let L := sInf (crossoverProfile A b D w '' Ioi 0) - D*(max 0 (-w))^2
    ∀ a < L, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      a < (lineHessian (normalizeCost 1 (t^5*share t) (t^5*(1-share t)) (cap t)) (p t).1 (p t).2 -
        capBaseline rho (cap t))/t^2 := by
  intro A b D L a ha
  let W (t : ℝ) := (1-rho/cap t)/t
  let m (t : ℝ) := capMean (p t)
  let g (t : ℝ) := capGap (p t)
  let mBase (t : ℝ) := min 1 (rho/cap t)
  let penalty (t : ℝ) :=
    share t*lineHessian (normalizeCost 0 1 0 (cap t)) (p t).1 (p t).2 +
    (1-share t)*lineHessian (normalizeCost 0 0 1 (cap t)) (p t).1 (p t).2
  let B (t : ℝ) := (g t)^3 * penalty t
  let D' (t : ℝ) := radialCoefficient (cap t) rho (m t)
  let C (t : ℝ) := radialCoefficient (cap t) rho (mBase t) * (max 0 (-W t))^2
  let C0 := D*(max 0 (-w))^2
  let L0 := sInf (crossoverProfile A b D w '' Ioi 0)
  have hC1 : rho*1 < 1 := by simpa using hr.2
  have hA : 0 < A := anchorScaleCoefficient_pos zero_lt_one hC1
  have hb : 0 < b := leadingGap_pos zero_lt_one hC1
  have hD : 0 < D := by
    unfold D radialScaleCoefficient
    have hn : 0 < 76-106*(rho*1)+72*(rho*1)^2 := by
      nlinarith only [sq_nonneg (rho*1-53/72)]
    have hs := sub_pos.mpr hC1
    exact div_pos (mul_pos hr.1 hn) (by positivity)
  have hChart := chart_limit hc hLoc.fst_nhds
  have hJoint : Tendsto (fun q : ℝ × ℝ => radialCoefficient q.1 rho q.2)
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
  have hBaseCoeff : Tendsto (fun t => radialCoefficient (cap t) rho (mBase t))
      (𝓝[>] 0) (𝓝 D) := by
    simpa only [Function.comp_def] using hJoint.comp hBasePair
  have hW0 : Tendsto (fun t => max 0 (-W t)) (𝓝[>] 0) (𝓝 (max 0 (-w))) :=
    (tendsto_const_nhds (x := (0 : ℝ))).max hw.neg
  have hC : Tendsto C (𝓝[>] 0) (𝓝 C0) := hBaseCoeff.mul (hW0.pow 2)
  have hB : Tendsto B (𝓝[>] 0) (𝓝 b) :=
    moving_cap_regularized_gap_mixtures hr hc hp hLoc share hShare
  have hSum : a+C0 < L0 := by change a < L0-C0 at ha; linarith only [ha]
  obtain ⟨d,hd,hdL⟩ := exists_between hSum
  have hProf : Tendsto (fun K : ℝ => K) (𝓝[<] A) (𝓝 A) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hChoice : ∀ᶠ K in 𝓝[<] A,
      ∀ᶠ t in 𝓝[>] 0, ∀ y > 0, ∀ r ≥ y,
        d < K*y^2+B t/y^3+D' t*(r-W t)^2 := by
    -- The scalar comparison applies on the product filter in (K,t).
    have hPK : Tendsto (fun q : ℝ × ℝ => q.1) ((𝓝[<] A) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 A) :=
      hProf.comp tendsto_fst
    have hPT : Tendsto (fun q : ℝ × ℝ => q.2) ((𝓝[<] A) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝[>] (0 : ℝ)) :=
      tendsto_snd
    have hCompare := crossover_lower hA hb hD hPK (hB.comp hPT) (hD'.comp hPT) (hw.comp hPT) hdL
    exact hCompare.curry
  have hLt : ∀ᶠ K in 𝓝[<] A, K < A := self_mem_nhdsWithin (s := Iio A)
  obtain ⟨K,hK,hEstimate⟩ := (hLt.and hChoice).exists
  have hSchur := hChart.eventually (moving_anchor_schur hr hRoot
    (show K < (30*rho^2-33*rho+36)/(1-rho) by simpa [A,anchorScaleCoefficient] using hK))
  have hCaps := hc.eventually (Ioo_mem_nhds hr.1 hr.2)
  filter_upwards [hCaps,hp,hSchur,hEstimate,hC.eventually (Iio_mem_nhds (by linarith : C0 < d-a)),
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hct hpt hSt hE hCt ht
  change 0 < t at ht
  have hu : 0 < (p t).1.1 := hpt.1.1
  have huv : (p t).1.1 < (p t).1.2 := hpt.1.2.1
  have hv : (p t).1.2 ≤ 1 := hpt.1.2.2
  have hg : 0 < g t := by dsimp [g,capGap,halfGap]; linarith only [huv]
  have hm : 0 < m t := by dsimp [m,capMean]; linarith only [hu,huv]
  have hm1 : m t ≤ 1 := by dsimp [m,capMean]; linarith only [huv,hv]
  have hx := (mul_le_of_le_one_right hct.1.le hm1).trans_lt hct.2
  have hrY : g t/t ≤ (1-m t)/t :=
    div_le_div_of_nonneg_right (by dsimp [g,m,capGap,capMean,halfGap]; linarith only [hv]) ht.le
  have hBound := hE (g t/t) (div_pos hg ht) ((1-m t)/t) hrY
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
  linarith only [hBound,hRexact,hAs,hCt]

set_option maxHeartbeats 1200000 in
-- The trial uses exact rational identities for the three Hessian contributions.
private theorem moving_cap_trial_limit {rho w y : ℝ} (hr : rho ∈ Ioo 0 1)
    (hRoot : anchorRadialNumerator rho = 0) {cap : ℝ → ℝ}
    (hc : Tendsto cap (𝓝[>] 0) (𝓝 rho))
    (hw : Tendsto (fun t : ℝ => (1-rho/cap t)/t) (𝓝[>] 0) (𝓝 w))
    {share : ℝ → ℝ} (hShare : ∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1) (hy : 0 < y) :
    let A := anchorScaleCoefficient rho 1
    let b := leadingGap rho 1
    let D := radialScaleCoefficient rho 1
    let p (t : ℝ) := movingTrial y ((1-rho/cap t)/t) t
    Tendsto (fun t : ℝ =>
      (lineHessian (normalizeCost 1 (t^5*share t) (t^5*(1-share t)) (cap t)) (p t).1 (p t).2 -
        capBaseline rho (cap t))/t^2)
      (𝓝[>] 0) (𝓝 (crossoverProfile A b D w y - D*(max 0 (-w))^2)) := by
  intro A b D p
  let W (t : ℝ) := (1-rho/cap t)/t
  let m (t : ℝ) := capMean (p t)
  let g (t : ℝ) := capGap (p t)
  let mBase (t : ℝ) := min 1 (rho/cap t)
  let penalty (t : ℝ) :=
    share t*lineHessian (normalizeCost 0 1 0 (cap t)) (p t).1 (p t).2 +
    (1-share t)*lineHessian (normalizeCost 0 0 1 (cap t)) (p t).1 (p t).2
  let B (t : ℝ) := (g t)^3 * penalty t
  let D' (t : ℝ) := radialCoefficient (cap t) rho (m t)
  let C (t : ℝ) := radialCoefficient (cap t) rho (mBase t) * (max 0 (-W t))^2
  let C0 := D*(max 0 (-w))^2
  obtain ⟨hp,hLoc⟩ := moving_trial_geometry hy hw
  have hChart := chart_limit hc hLoc.fst_nhds
  have hJoint : Tendsto (fun q : ℝ × ℝ => radialCoefficient q.1 rho q.2)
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
  have hBaseCoeff : Tendsto (fun t => radialCoefficient (cap t) rho (mBase t))
      (𝓝[>] 0) (𝓝 D) := by
    simpa only [Function.comp_def] using hJoint.comp hBasePair
  have hW0 : Tendsto (fun t => max 0 (-W t)) (𝓝[>] 0) (𝓝 (max 0 (-w))) :=
    (tendsto_const_nhds (x := (0 : ℝ))).max hw.neg
  have hC : Tendsto C (𝓝[>] 0) (𝓝 C0) := hBaseCoeff.mul (hW0.pow 2)
  have hB : Tendsto B (𝓝[>] 0) (𝓝 b) :=
    moving_cap_regularized_gap_mixtures hr hc hp hLoc share hShare
  have hAcont : ContinuousAt (fun q : ℝ × ℝ × ℝ => gapCoefficient q.1 q.2.1 q.2.2)
      (rho,1,0) := by
    have hX : 1-rho ≠ 0 := (sub_pos.mpr hr.2).ne'
    unfold gapCoefficient
    fun_prop (disch := first | positivity | simp [hX])
  have hAv : gapCoefficient rho 1 0 = A := by
    simpa [A,anchorScaleCoefficient] using
      (gap_coefficient_at_zero (c := rho) zero_lt_one (by simpa using hr.2))
  have hAT : Tendsto (fun t => gapCoefficient (cap t) (m t) (g t)) (𝓝[>] 0) (𝓝 A) := by
    have hChart' : Tendsto (fun t => (cap t,m t,g t)) (𝓝[>] 0) (𝓝 (rho,1,0)) := hChart
    have h := hAcont.tendsto.comp hChart'
    rw [hAv] at h
    simpa only [Function.comp_def] using h
  have max_sub (u : ℝ) : max y u-u = max 0 (y-u) := by
    rcases le_total y u with h | h
    · simp [max_eq_right h,max_eq_left (sub_nonpos.mpr h)]
    · simp [max_eq_left h,max_eq_right (sub_nonneg.mpr h)]
  have hMax : Tendsto (fun t => max 0 (y-W t)) (𝓝[>] 0) (𝓝 (max 0 (y-w))) :=
    (tendsto_const_nhds (x := (0 : ℝ))).max ((tendsto_const_nhds (x := y)).sub hw)
  have hModel := ((hAT.mul_const (y^2)).add (hB.div_const (y^3))).add
    ((hD'.mul (hMax.pow 2)).sub hC)
  have hAt : A*y^2+b/y^3+(D*(max 0 (y-w))^2-C0) =
      crossoverProfile A b D w y - D*(max 0 (-w))^2 := by
    simp only [crossoverProfile,C0]
    ring
  rw [hAt] at hModel
  refine hModel.congr' ?_
  filter_upwards [hp,hc.eventually (Ioo_mem_nhds hr.1 hr.2),
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hpt hct ht
  change 0 < t at ht
  have hu : 0 < (p t).1.1 := hpt.1.1
  have huv : (p t).1.1 < (p t).1.2 := hpt.1.2.1
  have hv : (p t).1.2 ≤ 1 := hpt.1.2.2
  have hm : 0 < m t := by dsimp only [m,capMean]; linarith only [hu,huv]
  have hm1 : m t ≤ 1 := by dsimp only [m,capMean]; linarith only [huv,hv]
  have hg : 0 < g t := by dsimp only [g,capGap,halfGap]; linarith only [huv]
  have hmg : |g t| < m t := by
    rw [abs_of_pos hg]
    dsimp only [g,m,capGap,capMean,halfGap]
    linarith only [hu]
  have hx := (mul_le_of_le_one_right hct.1.le hm1).trans_lt hct.2
  have hGexact : g t = t*y := by dsimp [g,capGap,halfGap,p,movingTrial]; ring
  have hMexact : m t = 1-t*max y (W t) := by dsimp [m,capMean,p,movingTrial,W]; ring
  have hR : (1-m t)/t-W t = max 0 (y-W t) := by
    rw [hMexact,show 1-(1-t*max y (W t)) = t*max y (W t) by ring]
    rw [mul_comm t, mul_div_cancel_right₀ _ ht.ne',max_sub]
  have hRexact := moving_radial_identity hct.1 hr hRoot ht hm hx
  change (diagonalCurvature (cap t) (m t)-capBaseline rho (cap t))/t^2 =
    D' t*((1-m t)/t-W t)^2-C t at hRexact
  rw [hR] at hRexact
  have hAexact := anchor_trial_exact hm hx hmg
  rw [show (m t-g t,m t+g t) = (p t).1 from chart_of_two_depths _] at hAexact
  have hd : (p t).2 = antiDirection := rfl
  rw [← hd] at hAexact
  have hSplit := hessian_add_weights (α := 1) (β := t^5*share t) (γ := t^5*(1-share t))
    (show cap t ∈ Ioc 0 1 from ⟨hct.1,hct.2.le⟩) hpt
  have hPexact : t^5*penalty t/t^2 = B t/y^3 := by
    dsimp only [B]
    rw [hGexact]
    field_simp [ht.ne',hy.ne']
  have hATexact : (g t)^2*gapCoefficient (cap t) (m t) (g t)/t^2 =
      gapCoefficient (cap t) (m t) (g t)*y^2 := by
    nth_rw 1 [hGexact]
    field_simp [ht.ne']
  change gapCoefficient (cap t) (m t) (g t)*y^2+B t/y^3 +
      (D' t*(max 0 (y-W t))^2-C t) = _
  rw [hSplit,hAexact,← hPexact,← hATexact,← hRexact]
  dsimp only [penalty]
  ring

set_option maxHeartbeats 1800000 in
-- The infimum argument binds the full weighted Hessian family to the local estimates.
theorem moving_cap_weak_gap_asymptotic :
    let readCurvature := fun weights : ℝ × ℝ × ℝ =>
      sInf ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        lineHessian (normalizeCost 1 weights.1 weights.2.1 weights.2.2) p.1 p.2)
        '' cappedUnitDirections)
    ∀ {rho w : ℝ}, anchorRadialNumerator rho = 0 →
    ∀ {cap : ℝ → ℝ},
    Tendsto (fun t : ℝ => (1 - rho / cap t) / t) (𝓝[>] 0) (𝓝 w) →
    ∀ {share : ℝ → ℝ}, (∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1) →
    let Q (t : ℝ) := readCurvature (t^5 * share t, t^5 * (1 - share t), cap t)
    let A := (30*rho^2-33*rho+36)/(1-rho)
    let b := leadingGap rho 1
    let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
    Tendsto (fun t => (Q t-diagonalCurvature (cap t) (min 1 (rho/cap t)))/t^2)
      (𝓝[>] 0) (𝓝 (sInf ((fun y => A*y^2+b/y^3+D*((max 0 (y-w))^2-(max 0 (-w))^2))
        '' Ioi 0))) := by
  intro readCurvature rho w hRoot cap hw share hShare
  have hAeq : anchorScaleCoefficient rho 1 = (30*rho^2-33*rho+36)/(1-rho) := by
    simp [anchorScaleCoefficient]
  have hDeq : radialScaleCoefficient rho 1 = rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2) := by
    simp [radialScaleCoefficient]
  simp (config := { zeta := false }) only [← hAeq, ← hDeq]
  intro Q A b D
  have hr : rho ∈ Ioo 0 1 := by
    obtain ⟨r, hBracket, _, hUnique, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
    rw [hUnique rho hRoot]
    exact ⟨(by norm_num : (0 : ℝ) < 82224/100000).trans hBracket.1,
      hBracket.2.trans (by norm_num)⟩
  have hT0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hT : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin (s := Ioi (0 : ℝ))
  have hOffset : Tendsto (fun t => 1-rho/cap t) (𝓝[>] 0) (𝓝 0) := by
    have h := hT0.mul hw
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hT] with t ht
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ ht.ne']
  have hRatio : Tendsto (fun t => rho/cap t) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero, sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub hOffset
  have hc : Tendsto cap (𝓝[>] 0) (𝓝 rho) := by
    have h := (tendsto_const_nhds (x := rho)).div hRatio one_ne_zero
    rw [div_one] at h
    refine h.congr fun t => ?_
    exact div_div_cancel₀ hr.1.ne'
  let X := (ℝ × ℝ) × (ℝ × ℝ)
  let W (t : ℝ) := (1-rho/cap t)/t
  let H (t : ℝ) (p : X) := lineHessian (normalizeCost 1 0 0 (cap t)) p.1 p.2
  let G (t : ℝ) (p : X) :=
    lineHessian (normalizeCost 1 (t^5*share t) (t^5*(1-share t)) (cap t)) p.1 p.2
  let F (t : ℝ) (p : X) := G t p-capBaseline rho (cap t)
  let C := D*(max 0 (-w))^2
  let L := sInf (crossoverProfile A b D w '' Ioi 0) - C
  have hCaps := hc.eventually (Ioo_mem_nhds hr.1 hr.2)
  have hQ := cap_baseline_limit hr hc
  have hBounds : ∀ᶠ t in 𝓝[>] 0, ∀ p ∈ cappedUnitDirections,
      capBaseline rho (cap t) ≤ H t p ∧ H t p ≤ G t p := by
    filter_upwards [hT,hCaps,hShare] with t ht hct hs p hp
    have hct' : cap t ∈ Ioc 0 1 := ⟨hct.1,hct.2.le⟩
    refine ⟨(pure_anchor_glb_image hct hRoot).1 ⟨p,hp,rfl⟩,?_⟩
    change H t p ≤ lineHessian (normalizeCost 1 (t^5*share t) (t^5*(1-share t)) (cap t)) p.1 p.2
    rw [hessian_add_weights hct' hp]
    have hI := fixedCap_inner_hessian_nonneg (β := 1) zero_le_one hct' hp
    have hO := fixedCap_outer_hessian_nonneg (γ := 1) zero_le_one hct' hp
    exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (pow_nonneg ht.le _) hs.1) hI)).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (pow_nonneg ht.le _)
        (sub_nonneg.mpr hs.2)) hO))
  have hBelow : ∀ᶠ t in 𝓝[>] 0, 0 ∈ lowerBounds (F t '' cappedUnitDirections) := by
    filter_upwards [hBounds] with t ht
    rintro _ ⟨p,hp,rfl⟩
    exact sub_nonneg.mpr ((ht p hp).1.trans (ht p hp).2)
  have hBdd : ∀ᶠ t in 𝓝[>] 0, BddBelow (F t '' cappedUnitDirections) :=
    hBelow.mono fun _ ht => ⟨0,ht⟩
  have hTrial {y : ℝ} (hy : 0 < y) :
      (∀ᶠ t in 𝓝[>] 0, movingTrial y (W t) t ∈ cappedUnitDirections) ∧
      Tendsto (fun t : ℝ => F t (movingTrial y (W t) t)/t^2) (𝓝[>] 0)
        (𝓝 (crossoverProfile A b D w y-C)) :=
    ⟨(moving_trial_geometry hy hw).1,moving_cap_trial_limit hr hRoot hc hw hShare hy⟩
  have hInf : Tendsto (fun t => sInf (F t '' cappedUnitDirections)) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨hPt,hValue⟩ := hTrial zero_lt_one
    have hSmall : Tendsto (fun t => F t (movingTrial 1 (W t) t)) (𝓝[>] 0) (𝓝 0) := by
      refine (show Tendsto (fun t => (F t (movingTrial 1 (W t) t)/t^2)*t^2)
          (𝓝[>] 0) (𝓝 0) from by simpa using hValue.mul (hT0.pow 2)).congr' ?_
      filter_upwards [hT] with t ht
      exact div_mul_cancel₀ _ (pow_ne_zero _ ht.ne')
    refine tendsto_const_nhds.squeeze' hSmall ?_ ?_
    · exact hBelow.mono fun t ht => le_csInf (feasible_nonempty.image (F t)) ht
    · filter_upwards [hPt,hBdd] with t ht hb
      exact csInf_le hb ⟨_,ht,rfl⟩
  have hA : 0 < A := anchorScaleCoefficient_pos zero_lt_one (by simpa using hr.2)
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hr.2)
  have hD : 0 < D := by
    have hn : 0 < 76-106*rho+72*rho^2 := by nlinarith only [sq_nonneg (rho-53/72)]
    have hs := sub_pos.mpr hr.2
    simpa [D,radialScaleCoefficient] using
      (div_pos (mul_pos hr.1 hn) (by positivity : 0 < 4*(1-rho)^2))
  have hProfile : BddBelow (crossoverProfile A b D w '' Ioi 0) :=
    crossoverProfile_bddBelow hA.le hb.le hD.le
  have hProfSet : (Ioi (0 : ℝ)).Nonempty := ⟨1,Set.mem_Ioi.mpr zero_lt_one⟩
  have hLEq : sInf ((fun y => A*y^2+b/y^3+D*((max 0 (y-w))^2-(max 0 (-w))^2))
        '' Ioi 0) = L := by
    have h : (fun y => A*y^2+b/y^3+D*((max 0 (y-w))^2-(max 0 (-w))^2)) =
        fun y => crossoverProfile A b D w y-C := by
      funext y
      unfold crossoverProfile C
      ring
    rw [h]
    exact sInf_sub_const hProfSet hProfile C
  rw [hLEq]
  have hLimit : Tendsto (fun t => (sInf (F t '' cappedUnitDirections)-0)/t^2)
      (𝓝[>] 0) (𝓝 L) := by
    apply scaled_infimum_of_recovery_and_local_lower feasible_nonempty F 0 L 2 hBdd hInf
    · intro a ha
      have h' : sInf (crossoverProfile A b D w '' Ioi 0) < a+C := by
        change sInf (crossoverProfile A b D w '' Ioi 0)-C < a at ha
        linarith only [ha]
      obtain ⟨_,⟨y,hy,rfl⟩,hY⟩ := exists_lt_of_csInf_lt (hProfSet.image _) h'
      have hy' : 0 < y := hy
      obtain ⟨hPt,hValue⟩ := hTrial hy'
      have hY' : crossoverProfile A b D w y-C < a := by linarith only [hY]
      filter_upwards [hPt,hValue.eventually (Iio_mem_nhds hY')] with t ht hv
      exact ⟨_,ht,by simpa only [sub_zero] using hv⟩
    · intro path hp hPath a ha
      have hG : Tendsto (fun t => G t (path t)) (𝓝[>] 0) (𝓝 (diagonalCurvature rho 1)) := by
        have hCombined := hPath.add hQ
        rw [zero_add] at hCombined
        refine hCombined.congr fun t => ?_
        exact sub_add_cancel (G t (path t)) (capBaseline rho (cap t))
      have hH : Tendsto (fun t => H t (path t)) (𝓝[>] 0) (𝓝 (diagonalCurvature rho 1)) := by
        refine hQ.squeeze' hG ?_ ?_
        · filter_upwards [hp,hBounds] with t ht hB
          exact (hB (path t) ht).1
        · filter_upwards [hp,hBounds] with t ht hB
          exact (hB (path t) ht).2
      have hLoc := moving_anchor_localization hr hRoot hc hp hH
      simpa only [sub_zero] using moving_cap_lower hr hRoot hc hw hp hLoc hShare a ha
  refine hLimit.congr' ?_
  filter_upwards [hBounds] with t ht
  have hBG : BddBelow (G t '' cappedUnitDirections) := by
    refine ⟨capBaseline rho (cap t),?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact (ht p hp).1.trans (ht p hp).2
  change (sInf (F t '' cappedUnitDirections)-0)/t^2 = (sInf (G t '' cappedUnitDirections)-
    capBaseline rho (cap t))/t^2
  rw [sub_zero,sInf_sub_const feasible_nonempty hBG]

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
