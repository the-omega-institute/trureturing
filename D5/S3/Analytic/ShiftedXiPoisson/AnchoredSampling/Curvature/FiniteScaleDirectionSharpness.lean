/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleDirectionSharpness
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleDirectionSharpness
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Feasible near-minimizers attaining the finite-scale squared direction error. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeakGapInfimum
/-! The squared direction error at finite-scale weak-gap near-minimizers. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleDirectionSharpness

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open AllPathWeakGap FixedCapAnchorRadial FixedCapWeakGap MovingCapWeakGap WeightedCappedLimit
open FiniteScaleWeakGapInfimum FiniteScaleWeightedComparison FiniteScaleGapComparison
open PureAnchorCurvatureLimit

open private rationalDomain isOpen_rationalDomain normalizeCost_slice_smoothOn from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit

private theorem direction_average {c w : ℝ} (hc : c ∈ Icc 0 1)
    {x : ℝ × ℝ} (hx : x ∈ depthTriangle 1) (u v : ℝ × ℝ) (r a : ℝ) :
    let H := lineHessian (normalizeCost 1 0 w c) x
    (H (r • u + a • v) + H (r • u - a • v)) / 2 =
      r^2 * H u + a^2 * H v := by
  intro H
  let L := iteratedFDeriv ℝ 2 (normalizeCost 1 0 w c) x
  let B (u : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
    continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ (L.curryLeft u)
  have hB : ∀ d, H d = B d d := by
    intro d
    have hOpen : IsOpen ((fun z : ℝ × ℝ => (c, z)) ⁻¹' rationalDomain) :=
      isOpen_rationalDomain.preimage (by fun_prop)
    have hEq : (Fin.cons d (Fin.snoc 0 d) : Fin 2 → ℝ × ℝ) = fun _ => d := by
      funext i
      fin_cases i <;> rfl
    rw [show H d = L (fun _ => d) from
      line_second_eq_second_frechet hOpen (normalizeCost_slice_smoothOn 1 0 w c)
        (mem_rationalDomain hc hx) d]
    simp only [B, continuousMultilinearCurryFin1_apply,
      ContinuousMultilinearMap.curryLeft_apply, hEq]
  simp only [hB, B, map_add, map_sub, map_smul, add_apply,
    sub_apply, smul_apply, smul_eq_mul]
  ring

private theorem mean_direction_bound {rho z : ℝ} (hRho : rho ∈ Ioo 0 1) (hz : 0 < z)
    {v : ℝ × ℝ} (hv : euclideanSquare v = 1) (hvSum : (v.1+v.2)^2 = 2) :
    ∃ M ≥ 0, ∃ eta > 0, ∀ t ∈ Ioo 0 eta,
      let x : ℝ × ℝ := (1-2*(t*z),1)
      x ∈ depthTriangle 1 ∧ lineHessian (normalizeCost 1 0 (t^5) rho) x v ≤ M := by
  let path (t : ℝ) : ℝ × ℝ := (1-2*(t*z),1)
  let f (t : ℝ) := lineHessian (normalizeCost 1 0 0 rho) (path t) v
  have hDom : (rho,((1:ℝ),(1:ℝ))) ∈ anchorDomain :=
    ⟨zero_lt_one,zero_lt_one,by linarith only [hRho.2]⟩
  have hCont : ContinuousAt f 0 := by
    have hMap : Continuous (fun t : ℝ => (rho,path t,v)) := by dsimp [path]; fun_prop
    have h := anchorHessian_continuousAt (α := 1) (d := v) hDom
    have hAt : (rho,path 0,v) = (rho,((1:ℝ),(1:ℝ)),v) := by simp [path]
    change ContinuousAt ((fun p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) =>
      lineHessian (normalizeCost 1 0 0 p.1) p.2.1 p.2.2) ∘
        (fun t : ℝ => (rho,path t,v))) 0
    exact ContinuousAt.comp (x := 0) (hAt.symm ▸ h) hMap.continuousAt
  obtain ⟨etaA,hEtaA,hAnchor⟩ := Metric.mem_nhds_iff.mp
    (hCont.eventually (Iio_mem_nhds (show f 0 < f 0 + 1 by linarith)))
  obtain ⟨C,hC,etaG,hEtaG,hGap⟩ := finite_scale_gap_comparison hRho
  let eta := min etaA (min 1 (min (1/(2*z)) (etaG/(2*z))))
  refine ⟨|f 0|+1+2*C/z^2,by positivity,eta,
    lt_min hEtaA (lt_min zero_lt_one (lt_min (by positivity) (by positivity))),?_⟩
  intro t ht x
  have hg : 0 < t*z := mul_pos ht.1 hz
  have htA := ht.2.trans_le (min_le_left etaA _)
  have htTail := ht.2.trans_le (min_le_right etaA _)
  have htOne : t ≤ 1 := htTail.le.trans (min_le_left _ _)
  have htTail' := htTail.trans_le (min_le_right (1:ℝ) _)
  have hSmall := (lt_div_iff₀ (show 0 < 2*z by positivity)).mp
    (htTail'.trans_le (min_le_left _ _))
  have hNear := (lt_div_iff₀ (show 0 < 2*z by positivity)).mp
    (htTail'.trans_le (min_le_right _ _))
  have hx : x ∈ depthTriangle 1 :=
    ⟨by dsimp [x]; linarith only [hSmall],by dsimp [x]; linarith only [hg],le_rfl⟩
  refine ⟨hx,?_⟩
  have hA : f t ≤ |f 0|+1 :=
    (hAnchor (Metric.mem_ball.mpr (by simpa [Real.dist_eq,abs_of_pos ht.1] using htA))).le.trans
      (add_le_add_left (le_abs_self _) _)
  have hNear' : |rho-rho|+1-x.1 < etaG := by
    simp only [sub_self, abs_zero, zero_add]
    dsimp [x]
    linarith only [hNear]
  have h := hGap hRho hx.1 hx.2.1 hx.2.2
    (show (0:ℝ) ∈ Icc 0 1 by norm_num) hNear' v hv
  change |(halfGap x)^3 *
    (0 * lineHessian (normalizeCost 0 1 0 rho) x v +
      (1-0) * lineHessian (normalizeCost 0 0 1 rho) x v) -
    leadingGap rho 1 * (1-(v.1+v.2)^2/2)| ≤ C*(|rho-rho|+1-x.1) at h
  have hG : halfGap x = t*z := by dsimp [halfGap,x]; ring
  have hDist : |rho-rho|+1-x.1 = 2*(t*z) := by
    simp only [sub_self, abs_zero, zero_add]
    dsimp [x]
    ring
  rw [hG,hDist,hvSum] at h
  simp only [zero_mul, zero_add, sub_zero, one_mul, show (1:ℝ)-0=1 by norm_num,
    show (1:ℝ)-2/2=0 by norm_num, mul_zero] at h
  have hW : t^5 * lineHessian (normalizeCost 0 0 1 rho) x v ≤ (2*C/z^2)*t^3 := by
    have hUpper := (abs_le.mp h).2
    have hOuter : lineHessian (normalizeCost 0 0 1 rho) x v ≤ (2*C)/(t*z)^2 := by
      apply (le_div_iff₀ (pow_pos hg 2)).2
      apply (mul_le_mul_iff_right₀ hg).mp
      calc
        _ = (t*z)^3 * lineHessian (normalizeCost 0 0 1 rho) x v := by ring
        _ ≤ _ := hUpper.trans_eq (by ring)
    calc
      _ ≤ t^5*((2*C)/(t*z)^2) := mul_le_mul_of_nonneg_left hOuter (pow_nonneg ht.1.le 5)
      _ = _ := by field_simp [ht.1.ne', hz.ne'] <;> ring
  have htCube : t^3 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1.le htOne 3
  rw [hessian_add_weights (show rho ∈ Ioc 0 1 from ⟨hRho.1,hRho.2.le⟩)
    (show (x,v) ∈ cappedUnitDirections from ⟨hx,hv⟩),zero_mul,add_zero]
  change f t + t^5 * lineHessian (normalizeCost 0 0 1 rho) x v ≤ _
  exact add_le_add hA (hW.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left htCube (by positivity : 0 ≤ 2*C/z^2)))

private theorem choose_direction {c w a : ℝ} (hc : c ∈ Icc 0 1) (ha : a ^ 2 ≤ 1)
    {x : ℝ × ℝ} (hx : x ∈ depthTriangle 1) :
    let H := lineHessian (normalizeCost 1 0 w c) x
    let u : ℝ × ℝ := (Real.sqrt 2/2,-(Real.sqrt 2/2))
    let v : ℝ × ℝ := (Real.sqrt 2/2,Real.sqrt 2/2)
    ∃ d : ℝ × ℝ, euclideanSquare d = 1 ∧ (d.1+d.2)^2 = 2*a^2 ∧
      H d ≤ (1-a^2)*H u+a^2*H v := by
  intro H u v
  let r := Real.sqrt (1-a^2)
  have hr : r^2 = 1-a^2 := Real.sq_sqrt (sub_nonneg.mpr ha)
  have hs := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  have hTrial (b : ℝ) (hb : b^2 = a^2) :
      euclideanSquare (r • u + b • v) = 1 ∧
      (((r • u + b • v : ℝ × ℝ)).1+((r • u + b • v : ℝ × ℝ)).2)^2 = 2*a^2 := by
    change ((r*(Real.sqrt 2/2) + b*(Real.sqrt 2/2))^2 +
      (r*(-(Real.sqrt 2/2)) + b*(Real.sqrt 2/2))^2 = 1) ∧
      ((r*(Real.sqrt 2/2) + b*(Real.sqrt 2/2)) +
        (r*(-(Real.sqrt 2/2)) + b*(Real.sqrt 2/2)))^2 = 2*a^2
    constructor
    · calc
        _ = (Real.sqrt 2)^2/2*(r^2+b^2) := by ring
        _ = _ := by rw [hs,hr,hb]; ring
    · calc
        _ = (Real.sqrt 2)^2*b^2 := by ring
        _ = _ := by rw [hs,hb]
  have hNeg : r • u - a • v = r • u + (-a) • v := by rw [neg_smul,sub_eq_add_neg]
  have hAvg := direction_average (w := w) hc hx u v r a
  change (H (r • u+a • v)+H (r • u-a • v))/2 = r^2*H u + a^2*H v at hAvg
  rw [hr] at hAvg
  rcases le_total (H (r • u+a • v)) (H (r • u-a • v)) with h | h
  · exact ⟨r • u+a • v,(hTrial a rfl).1,(hTrial a rfl).2,by linarith only [h,hAvg]⟩
  · have hd := hTrial (-a) (by ring)
    rw [← hNeg] at hd
    exact ⟨r • u-a • v,hd.1,hd.2,by linarith only [h,hAvg]⟩

set_option maxHeartbeats 600000 in
/-- At the radial threshold the squared direction deviation has the same scale
as the full near-minimizer budget along a feasible family. -/
theorem finite_scale_direction_exponent_witness :
    let readH (input : ℝ × ℝ × ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) :=
      let (c,t,s,p) := input
      lineHessian (normalizeCost 1 (t^5*s) (t^5*(1-s)) c) p.1 p.2
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := (30*rho^2-33*rho+36)/(1-rho)
    let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
    let b := leadingGap rho 1
    let P := sInf (centeredProfile A b D 0 '' Ioi 0)
    0 < P ∧ ∃ z > 0, centeredProfile A b D 0 z = P ∧
      ∃ C ≥ 0, ∃ eta > 0, ∀ ε ∈ Ioo 0 eta,
        let t := ε^3
        let x : ℝ × ℝ := (1-2*(t*z),1)
        let H (p : (ℝ × ℝ) × (ℝ × ℝ)) := readH (rho,t,0,p)
        let Q := sInf (H '' cappedUnitDirections)
        ∃ d : ℝ × ℝ,
          let delta := t+(H (x,d)-Q)/(t^2*P)
          (x,d) ∈ cappedUnitDirections ∧ 0 < delta ∧ delta ≤ C*ε^2 ∧
            (d.1+d.2)^2/(t^2*P) = 2*ε^2/P := by
  intro readH rho hRoot A D b P
  obtain ⟨_,hInterval,_,hUnique,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hRho : rho ∈ Ioo 0 1 := hUnique rho hRoot ▸
    ⟨(by norm_num : 0 < (82224/100000 : ℝ)).trans hInterval.1,
      hInterval.2.trans (by norm_num)⟩
  have hCap : rho ∈ Icc 0 1 := ⟨hRho.1.le,hRho.2.le⟩
  have hCap' : rho ∈ Ioc 0 1 := ⟨hRho.1,hRho.2.le⟩
  have hSplit : (0:ℝ) ∈ Icc 0 1 := by norm_num
  obtain ⟨C₁,hC₁,eta₁,hEta₁,hInf⟩ := finite_scale_weak_gap_infimum hRoot
  obtain ⟨y,hy,C₂,hC₂,eta₂,hEta₂,hTrial⟩ := (finite_scale_weighted_comparison hRoot).2
  let z := y 0
  have hy0 : 0 < y 0 := (hy 0).1
  have hz : 0 < z := hy0
  have hMin : centeredProfile A b D 0 z = P := (hy 0).2
  have hP : 0 < P := by
    have h := (hInf hRho (show 0 < eta₁/2 by positivity) hSplit
      (by simpa [sub_self] using (show eta₁/2 < eta₁ by linarith))).1
    simpa only [div_self hRho.1.ne', sub_self, zero_div] using h
  let u : ℝ × ℝ := (Real.sqrt 2/2,-(Real.sqrt 2/2))
  let v : ℝ × ℝ := (Real.sqrt 2/2,Real.sqrt 2/2)
  have hvSum : (v.1+v.2)^2 = 2 := by
    have hs := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
    change (Real.sqrt 2/2+Real.sqrt 2/2)^2 = 2
    convert hs using 1 <;> ring
  have hv : euclideanSquare v = 1 := by
    change (Real.sqrt 2/2)^2+(Real.sqrt 2/2)^2 = 1
    nlinarith only [Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)]
  obtain ⟨M,hM,eta₃,hEta₃,hMean⟩ := mean_direction_bound hRho hz hv hvSum
  let B := capBaseline rho rho
  let eta := min 1 (min eta₁ (min eta₂ eta₃))
  refine ⟨hP,z,hz,hMin,1+C₁+C₂+(M+|B|)/P,by positivity,eta,
    lt_min zero_lt_one (lt_min hEta₁ (lt_min hEta₂ hEta₃)),?_⟩
  intro ε hε t x H Q
  have hεOne : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
  have ht : 0 < t := pow_pos hε.1 3
  have htε₂ : t ≤ ε^2 := by
    dsimp [t]
    nlinarith only [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hεOne)]
  have hε₂ : ε^2 ≤ ε := by
    nlinarith only [mul_nonneg hε.1.le (sub_nonneg.mpr hεOne)]
  have htε := htε₂.trans hε₂
  have htTail := htε.trans_lt (hε.2.trans_le (min_le_right (1:ℝ) _))
  have ht₁ := htTail.trans_le (min_le_left eta₁ _)
  have htTail' := htTail.trans_le (min_le_right eta₁ _)
  have ht₂ := htTail'.trans_le (min_le_left eta₂ _)
  have ht₃ := htTail'.trans_le (min_le_right eta₂ _)
  obtain ⟨hx,hV⟩ := hMean t ⟨ht,ht₃⟩
  have hUpper := (hTrial hRho ht hSplit (by simpa using ht₂)).2.2.2
  simp only [div_self hRho.1.ne',sub_self,zero_div,abs_zero,zero_add,
    max_eq_right hy0.le,min_self,mul_zero,sub_zero,mul_one] at hUpper
  have hLower := (hInf hRho ht hSplit (by simpa using ht₁)).2
  simp only [div_self hRho.1.ne',sub_self,zero_div,abs_zero,zero_add,
    min_self,mul_zero,sub_zero,mul_one] at hLower
  have hRead (p : (ℝ × ℝ) × (ℝ × ℝ)) :
      H p = lineHessian (normalizeCost 1 0 (t^5) rho) p.1 p.2 := by
    dsimp [H,readH]
    rw [mul_zero,sub_zero,mul_one]
  have hHfun : H = (fun p => lineHessian (normalizeCost 1 0 (t^5) rho) p.1 p.2) :=
    funext hRead
  rw [← hHfun] at hLower
  have hDen : 0 < t^2*P := by positivity
  have hInfLower : (1-C₁*t)*(t^2*P) ≤ Q-diagonalCurvature rho 1 := by
    apply (le_div_iff₀ hDen).mp
    change 1-C₁*t ≤ (Q-diagonalCurvature rho 1)/(t^2*P)
    linarith only [(abs_le.mp hLower).1]
  have huBound : H (x,u)-Q ≤ (C₁+C₂)*t*(t^2*P) := by
    have hDepths : (1-t*z-t*z,1-t*z+t*z) = x := by
      apply Prod.ext <;> dsimp [x] <;> ring
    change lineHessian (normalizeCost 1 0 (t^5) rho) (1-t*z-t*z,1-t*z+t*z) u -
      diagonalCurvature rho 1 ≤ (1+C₂*t)*t^2*P at hUpper
    rw [hDepths] at hUpper
    have hTrialRead := hRead (x,u)
    change H (x,u) = lineHessian (normalizeCost 1 0 (t^5) rho) x u at hTrialRead
    rw [← hTrialRead] at hUpper
    nlinarith only [hUpper,hInfLower]
  have hAllLower : ∀ p ∈ cappedUnitDirections, B ≤ H p := by
    intro p hp
    have hAnchor := (pure_anchor_glb_image hRho hRoot).1 ⟨p,hp,rfl⟩
    have hOuter := fixedCap_outer_hessian_nonneg (γ := 1) zero_le_one hCap' hp
    rw [hRead,hessian_add_weights hCap' hp,zero_mul,add_zero]
    exact hAnchor.trans (le_add_of_nonneg_right (mul_nonneg (pow_nonneg ht.le _) hOuter))
  have hNonempty : (H '' cappedUnitDirections).Nonempty :=
    ⟨H (x,v),⟨(x,v),⟨hx,hv⟩,rfl⟩⟩
  have hQ : B ≤ Q := le_csInf hNonempty (by rintro _ ⟨p,hp,rfl⟩; exact hAllLower p hp)
  have hBdd : BddBelow (H '' cappedUnitDirections) :=
    ⟨B,by rintro _ ⟨p,hp,rfl⟩; exact hAllLower p hp⟩
  have hvBound : H (x,v)-Q ≤ M+|B| := by
    change lineHessian (normalizeCost 1 0 (t^5) rho) x v ≤ M at hV
    have hVRead := hRead (x,v)
    change H (x,v) = lineHessian (normalizeCost 1 0 (t^5) rho) x v at hVRead
    rw [← hVRead] at hV
    linarith only [hV,hQ,neg_le_abs B]
  let a := t*ε
  have ha : a^2 ≤ 1 := by
    have ha0 : 0 ≤ a := mul_nonneg ht.le hε.1.le
    have ha1 : a ≤ 1 :=
      (mul_le_of_le_one_right ht.le hεOne).trans (htε.trans hεOne)
    simpa using pow_le_pow_left₀ ha0 ha1 2
  obtain ⟨d,hd,hdSum,hdUpper⟩ := choose_direction (w := t^5) hCap ha hx
  change lineHessian (normalizeCost 1 0 (t^5) rho) x d ≤
    (1-a^2)*lineHessian (normalizeCost 1 0 (t^5) rho) x u +
      a^2*lineHessian (normalizeCost 1 0 (t^5) rho) x v at hdUpper
  change lineHessian (normalizeCost 1 0 (t^5) rho) (x,d).1 (x,d).2 ≤
    (1-a^2)*lineHessian (normalizeCost 1 0 (t^5) rho) (x,u).1 (x,u).2 +
      a^2*lineHessian (normalizeCost 1 0 (t^5) rho) (x,v).1 (x,v).2 at hdUpper
  rw [← hRead (x,d),← hRead (x,u),← hRead (x,v)] at hdUpper
  have hp : (x,d) ∈ cappedUnitDirections := ⟨hx,hd⟩
  have hQd := csInf_le hBdd (show H (x,d) ∈ H '' cappedUnitDirections from ⟨(x,d),hp,rfl⟩)
  refine ⟨d,hp,add_pos_of_pos_of_nonneg ht (div_nonneg (sub_nonneg.mpr hQd) hDen.le),?_,?_⟩
  · have hLin := mul_le_mul_of_nonneg_left huBound (sub_nonneg.mpr ha)
    have hQuad := mul_le_mul_of_nonneg_left hvBound (sq_nonneg a)
    have hBase : 0 ≤ (C₁+C₂)*t*(t^2*P) := by positivity
    have hLin' := mul_le_of_le_one_left hBase (show 1-a^2 ≤ 1 by nlinarith only [sq_nonneg a])
    have hCost : (H (x,d)-Q)/(t^2*P) ≤ (C₁+C₂)*t + ((M+|B|)/P)*ε^2 := by
      apply (div_le_iff₀ hDen).2
      have hEq : (((M+|B|)/P)*ε^2)*(t^2*P) = a^2*(M+|B|) := by
        dsimp [a]
        field_simp [hP.ne']
        <;> ring
      rw [add_mul,hEq]
      nlinarith only [hdUpper,hLin,hQuad,hLin']
    have hT := mul_le_mul_of_nonneg_left htε₂ (show 0 ≤ C₁+C₂ by positivity)
    nlinarith only [hCost,htε₂,hT]
  · rw [hdSum]
    dsimp [a]
    field_simp [ht.ne',hP.ne']
    <;> ring

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleDirectionSharpness
