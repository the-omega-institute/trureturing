/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/Anchor
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Radial expansion, Schur bound and localization at the anchor threshold. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Anchor
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Localization

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial WeightedCappedLimit

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
  (critical_radial_decomposition critical_radial_quadratic_coefficient U)
open private P from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Anchor

theorem cap_radial_coefficient_limit {rho : ℝ} (hr : rho ∈ Ioo 0 1) (hroot : anchorRadialNumerator rho = 0) :
    Tendsto (fun p : ℝ × ℝ => FixedCapWeakGap.radialCoefficient p.1 rho p.2) (𝓝 (rho, 1))
      (𝓝 (rho * (76 - 106*rho + 72*rho^2) / (4 * (1-rho)^2))) := by
  let K : ℝ × ℝ → ℝ := fun p => FixedCapWeakGap.radialCoefficient p.1 rho p.2
  have hD : U rho ≠ 0 := by
    unfold U
    exact mul_ne_zero (sub_pos.mpr hr.2).ne' (pow_ne_zero _ hr.1.ne')
  have hV : U ((rho, (1 : ℝ)).1 * (rho, (1 : ℝ)).2) ≠ 0 := by
    simpa only [Prod.fst, Prod.snd, mul_one] using hD
  have hK : ContinuousAt K (rho, 1) := by
    unfold K FixedCapWeakGap.radialCoefficient U P
    dsimp only
    fun_prop (disch := first | exact hD | exact hV | positivity |
      simp [hr.1.ne', (sub_pos.mpr hr.2).ne'])
  have hMap : ContinuousAt (fun y : ℝ => (rho, y)) 1 := by fun_prop
  have hFixed := (critical_radial_quadratic_coefficient (c := rho) (m := 1)
    hr.1 zero_lt_one (by simpa using hr.2) (by simpa using hroot)).2
  have hEq := tendsto_nhds_unique (hK.tendsto.comp hMap.tendsto) (by simpa [K, Function.comp_def] using hFixed)
  exact hEq ▸ hK.tendsto

theorem moving_radial_identity {c rho t m : ℝ} (hc : 0 < c) (hRho : rho ∈ Ioo 0 1)
    (hroot : anchorRadialNumerator rho = 0) (ht : 0 < t) (hm : 0 < m) (hx : c*m < 1) :
    let mFree := rho / c
    let mBase := min 1 mFree
    let w := (1 - mFree) / t
    let r := (1 - m) / t
    (diagonalCurvature c m - diagonalCurvature c mBase) / t^2 =
      FixedCapWeakGap.radialCoefficient c rho m * (r - w)^2 -
        FixedCapWeakGap.radialCoefficient c rho mBase * (max 0 (-w))^2 := by
  intro mFree mBase w r
  have hF : 0 < mFree := div_pos hRho.1 hc
  have hB : 0 < mBase := lt_min zero_lt_one hF
  have hCF : c * mFree = rho := by
    dsimp only [mFree]
    field_simp [hc.ne']
  have hCB : c * mBase < 1 := by
    calc
      c * mBase ≤ c * mFree := mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
      _ = rho := hCF
      _ < 1 := hRho.2
  have hCF' : c * mFree < 1 := hCF ▸ hRho.2
  have hRoot' : anchorRadialNumerator (c * mFree) = 0 := hCF ▸ hroot
  have hDiff := critical_radial_decomposition hc hF hm hCF' hx hRoot'
  have hBase := critical_radial_decomposition hc hF hB hCF' hCB hRoot'
  rw [hCF] at hDiff hBase
  have hM : (m - mFree) / t = w - r := by
    dsimp only [w, r]
    rw [← sub_div]
    congr 1
    ring
  have hB' : (mBase - mFree) / t = -(max 0 (-w)) := by
    by_cases h : mFree ≤ 1
    · have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr h) ht.le
      simp [mBase, min_eq_right h, max_eq_left (neg_nonpos.mpr hw)]
    · have hFree : 1 < mFree := lt_of_not_ge h
      have hw : w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hFree.le) ht.le
      simp [mBase, w, min_eq_left hFree.le, max_eq_right (neg_nonneg.mpr hw)]
  calc
    _ = (((m - mFree)^2 * FixedCapWeakGap.radialCoefficient c rho m) -
          ((mBase - mFree)^2 * FixedCapWeakGap.radialCoefficient c rho mBase)) / t^2 := by
        congr 1
        linarith only [hDiff, hBase]
    _ = FixedCapWeakGap.radialCoefficient c rho m * ((m - mFree) / t)^2 -
          FixedCapWeakGap.radialCoefficient c rho mBase * ((mBase - mFree) / t)^2 := by
        rw [div_pow, div_pow]
        ring
    _ = _ := by rw [hM, hB']; ring


open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial WeightedCappedLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
  (meanEntry gapEntry)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
  (gapCoefficient gap_coefficient_at_zero)
open private mixedCoefficient diagonals_at_zero_gap mixed_coefficient_at_root anchor_hessian_lower_by_schur from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Anchor
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
  (meanDiagonal gapDiagonal D)

theorem moving_anchor_schur {rho K : ℝ} (hr : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0)
    (hK : K < (30*rho^2-33*rho+36)/(1-rho)) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (rho,1,0),
      ∀ d : ℝ × ℝ, euclideanSquare d = 1 →
        diagonalCurvature p.1 p.2.1 + K*p.2.2^2 ≤
          lineHessian (normalizeCost 1 0 0 p.1) (p.2.1-p.2.2,p.2.1+p.2.2) d := by
  have hX : 1-rho ≠ 0 := (sub_pos.mpr hr.2).ne'
  let A : ℝ × ℝ × ℝ → ℝ := fun p => meanDiagonal p.1 p.2.1 p.2.2
  let W : ℝ × ℝ × ℝ → ℝ := fun p => gapDiagonal p.1 p.2.1 p.2.2
  let V : ℝ × ℝ × ℝ → ℝ := fun p => gapCoefficient p.1 p.2.1 p.2.2
  let B : ℝ × ℝ × ℝ → ℝ := fun p => mixedCoefficient p.1 p.2.1 p.2.2
  have hA : ContinuousAt A (rho,1,0) := by
    unfold A meanDiagonal D meanEntry
    fun_prop (disch := first | positivity | simp [hX])
  have hW : ContinuousAt W (rho,1,0) := by
    unfold W gapDiagonal D gapEntry
    fun_prop (disch := first | positivity | simp [hX])
  have hV : ContinuousAt V (rho,1,0) := by
    dsimp only [V, gapCoefficient]
    fun_prop (disch := first | positivity | simp [hX])
  have hB : ContinuousAt B (rho,1,0) := by
    dsimp only [B, mixedCoefficient, anchorRadialNumerator]
    fun_prop (disch := first | positivity | simp [hX])
  have hDiff := hA.sub hW
  have hc : rho * 1 < 1 := by simpa using hr.2
  have hD : W (rho,1,0) < A (rho,1,0) := diagonals_at_zero_gap zero_lt_one hc
  let L : ℝ × ℝ × ℝ → ℝ := fun p => V p - (B p)^2/(A p-W p)
  have hCont : ContinuousAt L (rho,1,0) :=
    hV.sub ((hB.pow 2).div hDiff (sub_pos.mpr hD).ne')
  have hAt : K < L (rho,1,0) := by
    change K < gapCoefficient rho 1 0 -
      (mixedCoefficient rho 1 0)^2/(meanDiagonal rho 1 0-gapDiagonal rho 1 0)
    have h := mixed_coefficient_at_root (c := rho) (m := 1) (by simpa using hRoot)
    rw [h, gap_coefficient_at_zero zero_lt_one hc]
    simpa using hK
  have hM : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.2.1) (rho,1,0) := by fun_prop
  have hC : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.1*p.2.1) (rho,1,0) := by fun_prop
  have hAbs : ContinuousAt (fun p : ℝ × ℝ × ℝ => |p.2.2|-p.2.1) (rho,1,0) := by fun_prop
  have hAbs0 : |(rho,(1:ℝ),(0:ℝ)).2.2|-(rho,(1:ℝ),(0:ℝ)).2.1 < 0 := by norm_num
  filter_upwards [hCont.eventually (Ioi_mem_nhds hAt),
    hDiff.eventually (Ioi_mem_nhds (sub_pos.mpr hD)), hM.eventually (Ioi_mem_nhds zero_lt_one),
    hC.eventually (Iio_mem_nhds hc), hAbs.eventually (Iio_mem_nhds hAbs0)]
    with p hL hPos hP hCP hGP d hd
  have hBase := anchor_hessian_lower_by_schur (c := p.1) (g := p.2.2) hP hCP
    (sub_neg.mp hGP) (sub_pos.mp hPos) hd
  have hScale := mul_le_mul_of_nonneg_left (le_of_lt hL) (sq_nonneg p.2.2)
  change diagonalCurvature p.1 p.2.1 + p.2.2^2 * L p ≤ _ at hBase
  rw [mul_comm K]
  exact (add_le_add_right hScale _).trans hBase


open PureAnchorCurvatureLimit
open private cap_anchor_floor cap_minimum_equality from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Localization
open private anchorCompactDirections anchorCompactDirections_compact extendedAnchorTriangle from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit
open private tendsto_readout_of_compact_level from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedJointCurvatureLimit

theorem moving_anchor_localization {I : Type*} {l : Filter I} {rho : ℝ} (hRho : rho ∈ Ioo 0 1)
    (hRoot : anchorRadialNumerator rho = 0) {cap : I → ℝ} (hCap : Tendsto cap l (𝓝 rho))
    {p : I → (ℝ × ℝ) × (ℝ × ℝ)} (hp : ∀ᶠ i in l, p i ∈ cappedUnitDirections)
    (hF : Tendsto (fun i => lineHessian (normalizeCost 1 0 0 (cap i)) (p i).1 (p i).2)
      l (𝓝 (diagonalCurvature rho 1))) :
    Tendsto (fun i => ((p i).1, (p i).2.1+(p i).2.2)) l (𝓝 (((1 : ℝ),1),0)) := by
  let q := diagonalCurvature rho 1
  let M := max (q+1) 1
  let δ := 3 / (4*M)
  let upper := (rho+1)/2
  have hUp : rho < upper := by dsimp [upper]; linarith [hRho.2]
  have hUpOne : upper < 1 := by dsimp [upper]; linarith [hRho.2]
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hqM : q < M := (lt_add_one q).trans_le (le_max_left _ _)
  have hCapE := hCap.eventually (Ioo_mem_nhds hRho.1 hUp)
  have hK : ∀ᶠ i in l, p i ∈ anchorCompactDirections δ := by
    filter_upwards [hp,hCapE,hF.eventually (Iio_mem_nhds hqM)] with i hi hc hSmall
    let z := (p i).1
    have hz : z ∈ extendedAnchorTriangle := ⟨hi.1.1,hi.1.2.1.le,hi.1.2.2⟩
    have h := cap_anchor_floor (show cap i ∈ Ioo 0 1 from ⟨hc.1,hc.2.trans hUpOne⟩) hz (p i).2
    rw [hi.2,mul_one] at h
    have hU1 : z.1 ≤ 1 := hz.2.1.trans hz.2.2
    have hProd : 4*z.1^2*z.2 ≤ 4*z.1 := by
      have h1 := mul_le_of_le_one_right (show 0 ≤ 4*z.1^2 by positivity) hz.2.2
      have h2 := mul_le_of_le_one_right (show 0 ≤ 4*z.1 by have := hz.1; positivity) hU1
      nlinarith only [h1,h2]
    have hu : 0 < z.1 := hz.1
    have hv : 0 < z.2 := hu.trans_le hz.2.1
    have hLower : 3/(4*z.1) ≤ 3/(4*z.1^2*z.2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hProd
    have hlt : 3/(4*z.1) < M := hLower.trans_lt (h.trans_lt hSmall)
    have hδu : δ < z.1 := by
      dsimp [δ]
      apply (div_lt_iff₀ (by positivity : 0 < 4*M)).2
      have := (div_lt_iff₀ (by positivity : 0 < 4*z.1)).1 hlt
      nlinarith only [this]
    exact ⟨hδu.le,hz.2.1,hz.2.2,hi.2⟩
  let K := Icc 0 upper ×ˢ anchorCompactDirections δ
  let x := fun i => (cap i,p i)
  have hX : ∀ᶠ i in l, x i ∈ K := by
    filter_upwards [hCapE,hK] with i hc hk
    exact ⟨⟨hc.1.le,hc.2.le⟩,hk⟩
  have hComp : IsCompact K := isCompact_Icc.prod (anchorCompactDirections_compact hδ)
  let H : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ :=
    fun a => lineHessian (normalizeCost 1 0 0 a.1) a.2.1 a.2.2
  have hH : ContinuousOn H K := by
    rintro ⟨c,z,d⟩ ⟨hc,hu,huv,hv,hd⟩
    refine ((anchorHessian_continuousAt (α := 1) (d := d) ?_)).continuousWithinAt
    refine ⟨hδ.trans_le hu,hδ.trans_le (hu.trans huv),?_⟩
    have hU := mul_le_of_le_one_right hc.1 (huv.trans hv)
    have hV := mul_le_of_le_one_right hc.1 hv
    linarith [hc.2]
  let f := fun a => |a.1-rho| + |H a-q|
  have hCont : ContinuousOn f K :=
    ((continuous_fst.continuousOn.sub continuousOn_const).abs).add
      ((hH.sub continuousOn_const).abs)
  have hNear : Tendsto (fun i => f (x i)) l (𝓝 0) := by
    have h1 := (hCap.sub (tendsto_const_nhds (x := rho))).abs
    have h2 := (hF.sub (tendsto_const_nhds (x := q))).abs
    simpa [f,x,H,q] using h1.add h2
  have hLevel : ∀ a ∈ K, f a = 0 → a.2.1 = (1,1) ∧ a.2.2.1+a.2.2.2 = 0 := by
    rintro ⟨c,z,d⟩ ⟨hc,hu,huv,hv,hd⟩ he
    dsimp [f] at he
    have hC : c = rho := sub_eq_zero.mp (abs_eq_zero.mp
      (by linarith only [he, abs_nonneg (H (c,z,d)-q), abs_nonneg (c-rho)]))
    subst c
    have hF' : H (rho,z,d) = q := sub_eq_zero.mp (abs_eq_zero.mp (by simpa using he))
    have hMin : min 1 (rho/rho) = 1 := by simp [hRho.1.ne']
    have hEq : lineHessian (normalizeCost 1 0 0 rho) z d =
      diagonalCurvature rho (min 1 (rho/rho)) := by simpa only [hMin] using hF'
    simpa only [hMin] using
      cap_minimum_equality hRho hRho.1 hRoot ⟨hδ.trans_le hu,huv,hv⟩ hd hEq
  have hU := tendsto_readout_of_compact_level (g := fun a => a.2.1.1)
    hComp hX hCont (by fun_prop) hNear
    (fun a ha he => congrArg Prod.fst (hLevel a ha he).1)
  have hV := tendsto_readout_of_compact_level (g := fun a => a.2.1.2)
    hComp hX hCont (by fun_prop) hNear
    (fun a ha he => congrArg Prod.snd (hLevel a ha he).1)
  have hDir := tendsto_readout_of_compact_level (g := fun a => a.2.2.1+a.2.2.2)
    hComp hX hCont (by fun_prop) hNear (fun a ha he => (hLevel a ha he).2)
  exact (hU.prodMk_nhds hV).prodMk_nhds hDir

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
