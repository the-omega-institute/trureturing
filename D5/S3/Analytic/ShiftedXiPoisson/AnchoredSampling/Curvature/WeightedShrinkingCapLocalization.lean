/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedShrinkingCapLocalization
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedShrinkingCapLocalization
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.ContDiff.Comp]
   utility: none
   digest: A smooth corner correction controls curvature and near-minimizers for any shrinking cap. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedNearMinimizerLocalization

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology

noncomputable section
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.OuterHessianCapRelative
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedHessianCapExpansion

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedShrinkingCapLocalization

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit

section

open Set
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeakOuterCurvatureLimit

private theorem anchor_corner_growth {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1)
    {d : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1) :
    2 * ((1-u) + (1-v)) + 4 * (d.1+d.2)^2
      ≤ lineHessian (limitingCost 1 0 0) (u, v) d - 4 := by
  have hv₀ := hu.trans_le huv
  have hu₁ := huv.trans hv
  let gap := 1 - u / v
  have hGap0 : 0 ≤ gap := sub_nonneg.mpr ((div_le_one hv₀).mpr huv)
  have hGap1 : gap < 1 := sub_lt_self _ (div_pos hu hv₀)
  have hInvGap : (1 - gap)⁻¹ = v / u := by
    dsimp only [gap]
    rw [sub_sub_cancel, inv_div]
  have hRel := anchorEdgeRayleigh_gap_floor hd hGap0 hGap1
  rw [hInvGap] at hRel
  have hGap : v-u ≤ gap := by
    change v-u ≤ 1-u/v
    rw [sub_div' hv₀.ne', one_mul]
    exact le_div_self (sub_nonneg.mpr huv) hv₀ hv
  have hRay : 4 ≤ anchorRayleigh d (v/u) := by
    nlinarith only [hRel,hGap0,sq_nonneg (d.1+d.2)]
  have hInv : 1 ≤ (v^5)⁻¹ := (one_le_inv₀ (pow_pos hv₀ _)).mpr (pow_le_one₀ hv₀.le hv)
  have hVpow : v^5 ≤ v := by
    calc
      v^5 = v^4*v := by ring
      _ ≤ 1*v := mul_le_mul_of_nonneg_right (pow_le_one₀ hv₀.le hv) hv₀.le
      _ = v := one_mul v
  have hInvV : 1-v ≤ (v^5)⁻¹ - 1 := by
    rw [le_sub_iff_add_le, ← one_div]
    apply (le_div_iff₀ (pow_pos hv₀ _)).mpr
    have hMul := mul_le_mul_of_nonneg_left hVpow (show 0 ≤ 1-v+1 by linarith)
    nlinarith only [hMul, sq_nonneg (1-v)]
  rw [anchorHessian_formula hu hv₀]
  have hProduct := mul_nonneg (sub_nonneg.mpr hInv) (sub_nonneg.mpr hRay)
  nlinarith only [hProduct, hInvV, hGap, sub_nonneg.mpr huv, hRel]

open Set
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit

private theorem depth_hessian_lipschitz {b δ : ℝ} {F : ℝ × (ℝ × ℝ) → ℝ} {W : Set (ℝ × (ℝ × ℝ))}
    (hW : IsOpen W) (hF : ContDiffOn ℝ 3 F W)
    (hBox : (Icc 0 b ×ˢ (Icc δ 1 ×ˢ Icc δ 1)) ⊆ W) :
    ∃ C ≥ 0, ∀ {c : ℝ} {z w d : ℝ × ℝ}, c ∈ Icc 0 b →
      z ∈ Icc δ 1 ×ˢ Icc δ 1 → w ∈ Icc δ 1 ×ˢ Icc δ 1 →
      |lineHessian (fun x => F (c,x)) w d - lineHessian (fun x => F (c,x)) z d|
        ≤ C * ‖w-z‖ * ‖d‖^2 := by
  let B := Icc (0:ℝ) b ×ˢ (Icc δ 1 ×ˢ Icc δ 1)
  let A := iteratedFDeriv ℝ 2 F
  have hA (p) (hp : p ∈ B) : ContDiffAt ℝ 1 A p :=
    ((hF p (hBox hp)).contDiffAt (hW.mem_nhds (hBox hp))).iteratedFDeriv_right
      (by norm_num)
  have hBound : ContinuousOn (fun p => ‖fderiv ℝ A p‖) B := fun p hp =>
    ((hA p hp).continuousAt_fderiv one_ne_zero).norm.continuousWithinAt
  have hCompact : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨m, hm⟩ := hCompact.bddAbove_image hBound
  refine ⟨max m 0, le_max_right _ _, ?_⟩
  intro c z w d hc hz hw
  have hConvex : Convex ℝ B :=
    (convex_Icc (0:ℝ) b).prod ((convex_Icc δ 1).prod (convex_Icc δ 1))
  have hM := hConvex.norm_image_sub_le_of_norm_fderiv_le
    (fun p hp => (hA p hp).differentiableAt one_ne_zero)
    (fun p hp => (hm ⟨p,hp,rfl⟩).trans (le_max_left m 0))
    (show (c,z) ∈ B from ⟨hc,hz⟩) (show (c,w) ∈ B from ⟨hc,hw⟩)
  have hAB : ‖A (c,w) - A (c,z)‖ ≤ max m 0 * ‖w-z‖ := by
    simpa [Prod.norm_def, max_eq_right (norm_nonneg (w-z))] using hM
  have hF₂ : ContDiffOn ℝ 2 F W := hF.of_le (by norm_num)
  have hLine (p : ℝ × ℝ) (hp : p ∈ Icc δ 1 ×ˢ Icc δ 1) :
      lineHessian (fun x => F (c,x)) p d = A (c,p) (fun _ => ((0:ℝ),d)) := by
    have hpW : (c,p) ∈ W := hBox ⟨hc,hp⟩
    simpa only [lineHessian, A, Prod.smul_mk, smul_zero, Prod.mk_add_mk, zero_add] using
      line_second_eq_second_frechet hW hF₂ hpW ((0:ℝ),d)
  rw [hLine z hz, hLine w hw]
  calc
    _ = ‖(A (c,w) - A (c,z)) (fun _ => ((0:ℝ),d))‖ := by simp
    _ ≤ ‖A (c,w) - A (c,z)‖ * ‖d‖^2 := by
      simpa [Fin.prod_const, Prod.norm_def, max_eq_right (norm_nonneg d)] using
        (A (c,w) - A (c,z)).le_opNorm (fun _ => ((0:ℝ),d))
    _ ≤ _ := mul_le_mul_of_nonneg_right hAB (sq_nonneg _)

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeakOuterCurvatureLimit

private def e₁ : ℝ × ℝ := (1,0)
private def e₂ : ℝ × ℝ := (0,1)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def bilinearFrom (A : E [×2]→L[ℝ] ℝ) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  (continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    A.curryLeft

private theorem bilinearFrom_eval (A : E [×2]→L[ℝ] ℝ) (d : E) :
    bilinearFrom A d d = A (fun _ => d) := by
  change continuousMultilinearCurryFin1 ℝ E ℝ (A.curryLeft d) d = _
  rw [continuousMultilinearCurryFin1_apply, ContinuousMultilinearMap.curryLeft_apply]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem corner_hessian_symmetry {f : (ℝ × ℝ) → ℝ}
    (hSwap : ∀ z : ℝ × ℝ, f (z.2,z.1) = f z) :
    lineHessian f (1,1) e₁ = lineHessian f (1,1) e₂ := by
  unfold lineHessian
  congr 1
  funext t
  simpa [e₁,e₂, Prod.smul_mk] using hSwap (1,t+1)

private theorem bilinearFrom_eval₂ (A : E [×2]→L[ℝ] ℝ) (x y : E) :
    bilinearFrom A x y = A ![x,y] := by
  change continuousMultilinearCurryFin1 ℝ E ℝ (A.curryLeft x) y = _
  rw [continuousMultilinearCurryFin1_apply, ContinuousMultilinearMap.curryLeft_apply]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem smooth_hessian_center {b δ : ℝ} {F : ℝ × (ℝ × ℝ) → ℝ} {W : Set (ℝ × (ℝ × ℝ))}
    (hδ : δ ≤ 1) (hW : IsOpen W) (hF : ContDiffOn ℝ 3 F W)
    (hBox : (Icc 0 b ×ˢ (Icc δ 1 ×ˢ Icc δ 1)) ⊆ W)
    (hSwap : ∀ c : ℝ, ∀ z : ℝ × ℝ, F (c,(z.2,z.1)) = F (c,z)) :
    ∃ C ≥ 0, ∀ {c : ℝ} {z d : ℝ × ℝ}, c ∈ Icc 0 b →
      z ∈ Icc δ 1 ×ˢ Icc δ 1 → d.1^2+d.2^2 = 1 →
      |lineHessian (fun x => F (c,x)) z d -
        lineHessian (fun x => F (c,x)) (1,1) (Real.sqrt 2/2,-(Real.sqrt 2/2))|
          ≤ C * (‖z-((1,1) : ℝ × ℝ)‖ + (d.1+d.2)^2) := by
  let A := iteratedFDeriv ℝ 2 F
  let d₀ : ℝ × ℝ := (Real.sqrt 2/2,-(Real.sqrt 2/2))
  let B := Icc (0:ℝ) b ×ˢ (Icc δ 1 ×ˢ Icc δ 1)
  let x₁ : ℝ × (ℝ × ℝ) := (0,e₁)
  let x₂ : ℝ × (ℝ × ℝ) := (0,e₂)
  have hF₂ : ContDiffOn ℝ 2 F W := hF.of_le (by norm_num)
  obtain ⟨C,hC,hLip⟩ := depth_hessian_lipschitz hW hF hBox
  have hCompact : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hA : ContinuousOn (fun p => ‖A p‖) B := by
    intro p hp
    exact (((hF₂ p (hBox hp)).contDiffAt (hW.mem_nhds (hBox hp))).continuousAt_iteratedFDeriv
      (k := 2) le_rfl).norm.continuousWithinAt
  obtain ⟨m,hm⟩ := hCompact.bddAbove_image hA
  refine ⟨max C (max m 0),hC.trans (le_max_left _ _), ?_⟩
  intro c z d hc hz hd
  have hCorner : ((1,1):ℝ × ℝ) ∈ Icc δ 1 ×ˢ Icc δ 1 := ⟨⟨hδ,le_rfl⟩,⟨hδ,le_rfl⟩⟩
  have hcW : (c,((1,1):ℝ × ℝ)) ∈ W := hBox ⟨hc,hCorner⟩
  let L := bilinearFrom (A (c,(1,1)))
  have hEval (w : ℝ × ℝ) :
      lineHessian (fun x => F (c,x)) (1,1) w = L (0,w) (0,w) := by
    have hEq := line_second_eq_second_frechet hW hF₂ hcW ((0:ℝ),w)
    rw [bilinearFrom_eval]
    simpa only [lineHessian, A, Prod.smul_mk, smul_zero, Prod.mk_add_mk, zero_add] using hEq
  have hSym : L x₁ x₁ = L x₂ x₂ := by
    change L (0,e₁) (0,e₁) = L (0,e₂) (0,e₂)
    rw [← hEval, ← hEval]
    exact corner_hessian_symmetry (hSwap c)
  have hCoord (d : ℝ × ℝ) :
      L (0,d) (0,d) =
        L x₁ x₁ * d.1^2 + (L x₁ x₂ + L x₂ x₁)*d.1*d.2 + L x₂ x₂*d.2^2 := by
    obtain ⟨x,y⟩ := d
    have hx : ((0:ℝ),(x,y)) = x • x₁ + y • x₂ := by
      simp [x₁,x₂,e₁,e₂, Prod.smul_mk, Prod.mk_add_mk]
    conv_lhs => rw [hx]
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    ring
  have hCenter : lineHessian (fun x => F (c,x)) (1,1) d -
      lineHessian (fun x => F (c,x)) (1,1) d₀ =
        ((L x₁ x₂+L x₂ x₁)/2)*(d.1+d.2)^2 := by
    rw [hEval d,hEval d₀,hCoord d,hCoord d₀,← hSym]
    have hR : (Real.sqrt 2/2)^2 = (1/2:ℝ) := edgeRotation_square
    change L x₁ x₁*d.1^2 + (L x₁ x₂+L x₂ x₁)*d.1*d.2+L x₁ x₁*d.2^2 -
      (L x₁ x₁*(Real.sqrt 2/2)^2+(L x₁ x₂+L x₂ x₁)*(Real.sqrt 2/2)*(-(Real.sqrt 2/2))+
        L x₁ x₁*(-(Real.sqrt 2/2))^2) = _
    rw [neg_sq, hR, show (L x₁ x₂+L x₂ x₁)*(Real.sqrt 2/2)*(-(Real.sqrt 2/2)) =
      -(L x₁ x₂+L x₂ x₁)*(1/2) by rw [← hR]; ring]
    linear_combination (L x₁ x₁-(L x₁ x₂+L x₂ x₁)/2)*hd
  have hNorm₁ : ‖x₁‖ = 1 := by norm_num [x₁,e₁,Prod.norm_def]
  have hNorm₂ : ‖x₂‖ = 1 := by norm_num [x₂,e₂,Prod.norm_def]
  have hLBound {x y : ℝ × (ℝ × ℝ)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      |L x y| ≤ max m 0 := by
    have hBound := (A (c,(1,1))).le_opNorm ![x,y]
    have hProd : (∏ i : Fin 2, ‖(![x,y] : Fin 2 → ℝ × (ℝ × ℝ)) i‖) = 1 := by
      rw [Fin.prod_univ_two]
      change ‖x‖ * ‖y‖ = 1
      rw [hx,hy,mul_one]
    rw [hProd,mul_one] at hBound
    have hOp : ‖A (c,(1,1))‖ ≤ m := hm ⟨(c,(1,1)),⟨hc,hCorner⟩,rfl⟩
    rw [show L x y = A (c,(1,1)) ![x,y] from bilinearFrom_eval₂ _ x y, ← Real.norm_eq_abs]
    exact hBound.trans (hOp.trans (le_max_left _ _))
  have hAvg : |(L x₁ x₂ + L x₂ x₁)/2| ≤ max m 0 := by
    have h := (abs_add_le (L x₁ x₂) (L x₂ x₁)).trans
      (add_le_add (hLBound hNorm₁ hNorm₂) (hLBound hNorm₂ hNorm₁))
    rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    exact (div_le_iff₀ (by norm_num)).mpr (by linarith only [h])
  have hdNorm : ‖d‖^2 ≤ 1 := by
    rw [Prod.norm_def]
    rcases le_total ‖d.1‖ ‖d.2‖ with h | h
    · rw [max_eq_right h, Real.norm_eq_abs, sq_abs]
      linarith only [hd, sq_nonneg d.1]
    · rw [max_eq_left h, Real.norm_eq_abs, sq_abs]
      linarith only [hd, sq_nonneg d.2]
  have hMove := hLip hc hCorner hz (d := d)
  rw [show ‖z-((1,1):ℝ × ℝ)‖ = ‖z-(1,1)‖ from rfl] at hMove
  have hDepth : |lineHessian (fun x => F (c,x)) z d - lineHessian (fun x => F (c,x)) (1,1) d|
      ≤ C*‖z-((1,1):ℝ × ℝ)‖ :=
    hMove.trans (mul_le_of_le_one_right (mul_nonneg hC (norm_nonneg _)) hdNorm)
  calc
    _ ≤ |lineHessian (fun x => F (c,x)) z d - lineHessian (fun x => F (c,x)) (1,1) d| +
        |lineHessian (fun x => F (c,x)) (1,1) d - lineHessian (fun x => F (c,x)) (1,1) d₀| := by
      exact abs_sub_le _ _ _
    _ ≤ max C (max m 0)*‖z-((1,1):ℝ × ℝ)‖ + max C (max m 0)*(d.1+d.2)^2 := by
      rw [hCenter, abs_mul, abs_of_nonneg (sq_nonneg (d.1+d.2))]
      exact add_le_add
        (hDepth.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
        (mul_le_mul_of_nonneg_right (hAvg.trans (le_max_right _ _)) (sq_nonneg _))
    _ = _ := by rw [mul_add]

end

private def smoothDomain : Set (ℝ × (ℝ × ℝ)) :=
  {p | 0 < p.2.1 ∧ 0 < p.2.2 ∧ 0 < 2-p.1*(p.2.1+p.2.2) ∧
    0 < 2-p.1*p.2.1 ∧ 0 < 2-p.1*p.2.2}

private theorem smoothDomain_open : IsOpen smoothDomain :=
  (isOpen_lt continuous_const (by fun_prop : Continuous fun p : ℝ × (ℝ × ℝ) => p.2.1)).inter
  ((isOpen_lt continuous_const (by fun_prop : Continuous fun p : ℝ × (ℝ × ℝ) => p.2.2)).inter
  ((isOpen_lt continuous_const
    (by fun_prop : Continuous fun p : ℝ × (ℝ × ℝ) => 2-p.1*(p.2.1+p.2.2))).inter
  ((isOpen_lt continuous_const (by fun_prop : Continuous fun p : ℝ × (ℝ × ℝ) => 2-p.1*p.2.1)).inter
  (isOpen_lt continuous_const (by fun_prop : Continuous fun p : ℝ × (ℝ × ℝ) => 2-p.1*p.2.2)))))

private theorem compact_box_subset_smoothDomain :
    (Icc 0 (1/2:ℝ) ×ˢ (Icc (1/3:ℝ) 1 ×ˢ Icc (1/3:ℝ) 1)) ⊆ smoothDomain := by
  rintro ⟨c,u,v⟩ ⟨hc,hu,hv⟩
  have hcu := mul_le_of_le_one_right hc.1 hu.2
  have hcv := mul_le_of_le_one_right hc.1 hv.2
  refine ⟨by linarith [hu.1], by linarith [hv.1], ?_, by linarith [hc.2], by linarith [hc.2]⟩
  rw [mul_add]
  linarith [hc.2]

private theorem smooth_anchor_first : ContDiffOn ℝ 3 (fun p : ℝ × (ℝ × ℝ) => anchorFirst p.2)
    smoothDomain := by
  rintro ⟨c,u,v⟩ ⟨hu,hv,_⟩
  apply ContDiffAt.contDiffWithinAt
  unfold anchorFirst
  fun_prop (disch := positivity)

private theorem smooth_anchor_second : ContDiffOn ℝ 3 (fun p : ℝ × (ℝ × ℝ) => anchorSecond p.1 p.2)
    smoothDomain := by
  rintro ⟨c,u,v⟩ ⟨hu,hv,ht,_,_⟩
  apply ContDiffAt.contDiffWithinAt
  unfold anchorSecond
  fun_prop (disch := positivity)

private theorem smooth_inner_third : ContDiffOn ℝ 3 (fun p : ℝ × (ℝ × ℝ) => innerThird p.1 p.2)
    smoothDomain := by
  rintro ⟨c,u,v⟩ ⟨hu,hv,_,hcU,hcV⟩
  apply ContDiffAt.contDiffWithinAt
  exact innerThird_smooth hu.ne' hv.ne' hcU.ne' hcV.ne' 3

private theorem anchorFirst_swap (z : ℝ × ℝ) : anchorFirst (z.2,z.1) = anchorFirst z := by
  unfold anchorFirst
  congr 1
  ring

private theorem anchorSecond_swap (c : ℝ) (z : ℝ × ℝ) :
    anchorSecond c (z.2,z.1) = anchorSecond c z := by
  unfold anchorSecond
  congr 1 <;> ring

private theorem innerThird_swap (c : ℝ) (z : ℝ × ℝ) :
    innerThird c (z.2,z.1) = innerThird c z := by
  unfold innerThird
  congr 1 <;> ring

private theorem depth_direction_le_anchor_excess {z d : ℝ × ℝ}
    (hz : z ∈ depthTriangle 1) (hd : d.1^2+d.2^2 = 1) :
    ‖z-((1,1):ℝ × ℝ)‖ + (d.1+d.2)^2 ≤
      lineHessian (limitingCost 1 0 0) z d-4 := by
  have h := anchor_corner_growth hz.1 hz.2.1.le hz.2.2 hd
  have hu := hz.2.1.le.trans hz.2.2
  have hv := hz.2.2
  have hDepth : ‖z-((1,1):ℝ × ℝ)‖ ≤ (1-z.1)+(1-z.2) := by
    rw [Prod.norm_def]
    change max ‖z.1-1‖ ‖z.2-1‖ ≤ _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hu),
      abs_of_nonpos (sub_nonpos.mpr hv)]
    exact max_le (by linarith) (by linarith)
  linarith only [h,hDepth,sq_nonneg (d.1+d.2),sub_nonneg.mpr hu,sub_nonneg.mpr hv]


def capSmoothCornerCorrection (α β c : ℝ) : ℝ :=
  let d : ℝ × ℝ := (Real.sqrt 2/2,-(Real.sqrt 2/2))
  c*(α+2*β)*lineHessian anchorFirst (1,1) d +
    c^2*(α+β)*lineHessian (anchorSecond c) (1,1) d +
    c^3*β*lineHessian (innerThird c) (1,1) d

private theorem centered_hessian_comparison :
    ∃ C ≥ 0, ∀ {α β γ c : ℝ}, 0 ≤ α → 0 ≤ β → 0 ≤ γ → c ∈ Icc 0 (1/2) →
      ∀ {z d : ℝ × ℝ}, z ∈ depthTriangle 1 → (1:ℝ)/3 ≤ z.1 → d.1^2+d.2^2 = 1 →
        |lineHessian (normalizeCost α β γ c) z d - lineHessian (limitingCost α β γ) z d -
          capSmoothCornerCorrection α β c| ≤
          C*c*(lineHessian (limitingCost α β γ) z d-4*(α+β)) := by
  let d₀ : ℝ × ℝ := (Real.sqrt 2/2,-(Real.sqrt 2/2))
  obtain ⟨A,hA,hFirst⟩ := smooth_hessian_center (by norm_num : (1:ℝ)/3 ≤ 1)
    smoothDomain_open smooth_anchor_first compact_box_subset_smoothDomain (fun _ => anchorFirst_swap)
  obtain ⟨B,hB,hSecond⟩ := smooth_hessian_center (by norm_num : (1:ℝ)/3 ≤ 1)
    smoothDomain_open smooth_anchor_second compact_box_subset_smoothDomain anchorSecond_swap
  obtain ⟨D,hD,hThird⟩ := smooth_hessian_center (by norm_num : (1:ℝ)/3 ≤ 1)
    smoothDomain_open smooth_inner_third compact_box_subset_smoothDomain innerThird_swap
  obtain ⟨E,hE,hOuter⟩ := normalized_outer_hessian_relative (b := 1/2) (by norm_num)
  let C := max (2*A+B+D) E
  have hC : 0 ≤ C := hE.trans (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro α β γ c hα hβ hγ hc z d hz hDepth hd
  have hBox : z ∈ Icc (1/3:ℝ) 1 ×ˢ Icc (1/3:ℝ) 1 :=
    ⟨⟨hDepth,hz.2.1.le.trans hz.2.2⟩,⟨hDepth.trans hz.2.1.le,hz.2.2⟩⟩
  let J := lineHessian anchorFirst z d-lineHessian anchorFirst (1,1) d₀
  let S := lineHessian (anchorSecond c) z d-lineHessian (anchorSecond c) (1,1) d₀
  let T := lineHessian (innerThird c) z d-lineHessian (innerThird c) (1,1) d₀
  let U := lineHessian (normalizeCost 0 0 1 c) z d-lineHessian (limitingCost 0 0 1) z d
  let X := lineHessian (limitingCost 1 0 0) z d-4
  let Y := lineHessian (limitingCost 0 0 1) z d
  have hX := depth_direction_le_anchor_excess hz hd
  have hX0 : 0 ≤ X := (by positivity : 0 ≤ ‖z-((1,1):ℝ × ℝ)‖+(d.1+d.2)^2).trans hX
  have hJ : |J| ≤ A*X := (hFirst hc hBox hd).trans (mul_le_mul_of_nonneg_left hX hA)
  have hS : |S| ≤ B*X := (hSecond hc hBox hd).trans (mul_le_mul_of_nonneg_left hX hB)
  have hT : |T| ≤ D*X := (hThird hc hBox hd).trans (mul_le_mul_of_nonneg_left hX hD)
  have hc' : c ∈ Icc (0:ℝ) 1 := ⟨hc.1,hc.2.trans (by norm_num)⟩
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hY : 0 ≤ Y := by
    have h := PureOuterCurvatureLimit.normalizedOuter_hessian_floor_extended (γ := 1)
      (by norm_num) h0 ⟨hz.1.le,hz.2.1,hz.2.2⟩ d
    rw [← PureOuterCurvatureLimit.normalizeCost_pureOuter, ← limitingHessian_eq hz] at h
    have hv := hz.1.trans hz.2.1
    have hg := sub_pos.mpr hz.2.1
    have hd' : 0 ≤ euclideanSquare d := add_nonneg (sq_nonneg _) (sq_nonneg _)
    exact (by positivity : 0 ≤ 3*(1:ℝ)*euclideanSquare d/(8*z.2^2*(z.2-z.1))).trans h
  have hU : |U| ≤ E*c*Y := by
    have h := hOuter hc hz.1.le hz.2.1 hz.2.2 d
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hc.1 hz.2.2) hE) hY)
  have hAnchor0 : normalizeCost 1 0 0 0 = limitingCost 1 0 0 := by
    funext x
    simp only [normalizeCost,limitingCost,zero_mul,sub_zero,one_mul,zero_div,add_zero]
    ring_nf
  have hFin := normalized_weight_reduction_hessian (α := α) (β := β) (γ := γ) hc' hz d
  have hZero := normalized_weight_reduction_hessian (α := α) (β := β) (γ := γ) h0 hz d
  rw [weighted_anchor_outer_hessian hc' hz,
    anchor_cap_hessian_expansion_at hz.1 (hz.1.trans hz.2.1)
      (mem_rationalDomain hc' hz).2.2.2.2] at hFin
  rw [weighted_anchor_outer_hessian h0 hz, hAnchor0, ← limitingHessian_eq hz, ← limitingHessian_eq hz] at hZero
  simp only [zero_pow (by decide : (3:ℕ) ≠ 0), mul_zero, zero_mul, add_zero] at hZero
  have hG : lineHessian (limitingCost α β γ) z d =
      (α+β) * lineHessian (limitingCost 1 0 0) z d + (β+γ)*Y :=
    hZero
  rw [hFin,hG]
  have hForm :
      (α+β)*(lineHessian (limitingCost 1 0 0) z d + c*lineHessian anchorFirst z d +
        c^2*lineHessian (anchorSecond c) z d) +
      (β+γ)*lineHessian (normalizeCost 0 0 1 c) z d +
        β*c*lineHessian anchorFirst z d + β*c^3*lineHessian (innerThird c) z d -
      ((α+β)*lineHessian (limitingCost 1 0 0) z d+(β+γ)*Y) -
        capSmoothCornerCorrection α β c =
        c*(α+2*β)*J+c^2*(α+β)*S+c^3*β*T+(β+γ)*U := by
    dsimp only [capSmoothCornerCorrection,d₀,J,S,T,U,Y]
    ring
  rw [hForm]
  have hc0 : 0 ≤ c := hc.1
  have hJcoef : 0 ≤ c*(α+2*β) := by positivity
  have hScoef : 0 ≤ c^2*(α+β) := by positivity
  have hTcoef : 0 ≤ c^3*β := by positivity
  have hUcoef : 0 ≤ β+γ := add_nonneg hβ hγ
  have hc2 : c^2 ≤ c := by
    have h := mul_le_of_le_one_right hc.1 hc'.2
    nlinarith only [h]
  have hc3 : c^3 ≤ c := by
    have h := mul_le_of_le_one_right hc.1 (show c^2 ≤ 1 from hc2.trans hc'.2)
    nlinarith only [h]
  have hAB : 0 ≤ α+β := add_nonneg hα hβ
  have hXA : 0 ≤ A*X := mul_nonneg hA hX0
  have hXB : 0 ≤ B*X := mul_nonneg hB hX0
  have hXD : 0 ≤ D*X := mul_nonneg hD hX0
  calc
    _ ≤ ((|c*(α+2*β)*J|+|c^2*(α+β)*S|)+|c^3*β*T|)+|(β+γ)*U| := by
      exact (abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ c*(α+2*β)*(A*X)+c^2*(α+β)*(B*X)+c^3*β*(D*X)+(β+γ)*(E*c*Y) := by
      rw [abs_mul, abs_of_nonneg hJcoef, abs_mul, abs_of_nonneg hScoef, abs_mul,
        abs_of_nonneg hTcoef, abs_mul, abs_of_nonneg hUcoef]
      exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hJ hJcoef)
        (mul_le_mul_of_nonneg_left hS hScoef)) (mul_le_mul_of_nonneg_left hT hTcoef))
        (mul_le_mul_of_nonneg_left hU hUcoef)
    _ ≤ C*c*((α+β)*X+(β+γ)*Y) := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hα] : α+2*β ≤ 2*(α+β)) hc.1) hXA
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 hAB) hXB
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul hc3 (by linarith only [hα] : β ≤ α+β)
        hβ hc.1) hXD
      have h4 := mul_le_mul_of_nonneg_right (le_max_left (2*A+B+D) E)
        (mul_nonneg hc.1 (mul_nonneg hAB hX0))
      have h5 := mul_le_mul_of_nonneg_right (le_max_right (2*A+B+D) E)
        (mul_nonneg hc.1 (mul_nonneg hUcoef hY))
      dsimp only [C]
      nlinarith only [h1,h2,h3,h4,h5]
    _ = _ := by dsimp only [X]; ring



open Set Filter Topology

private theorem centered_infima_bracket {X : Type*} {D : Set X} {F G : X → ℝ}
    {M L J B q : ℝ} (hq : q ≤ 1)
    (hLower : ∀ x ∈ D, L ≤ G x)
    (hRel : ∀ x ∈ D, |F x-G x-J| ≤ q*(G x-B))
    (hZero : ∃ x ∈ D, G x = L ∧ M ≤ F x)
    (hFinite : ∀ η > 0, ∃ x ∈ D, F x ≤ M+η) :
    L - q*(L-B) ≤ M-J ∧ M-J ≤ L+q*(L-B) := by
  obtain ⟨x,hx,hxG,hxF⟩ := hZero
  have hxRel := (abs_le.mp (hRel x hx)).2
  rw [hxG] at hxRel
  constructor
  · by_contra! h
    let η := (L - q*(L-B) - (M-J))/2
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨y,hy,hyF⟩ := hFinite η hη
    have hyRel := (abs_le.mp (hRel y hy)).1
    have hyG := mul_le_mul_of_nonneg_left (hLower y hy) (sub_nonneg.mpr hq)
    dsimp [η] at hyF
    nlinarith only [hyG,hyF,hyRel,h]
  · linarith only [hxF,hxRel]

private theorem centered_pointwise_errors {X : Type*} {D : Set X} {F G : X → ℝ}
    {M L J B q : ℝ} (hq : q ≤ 1)
    (hLower : ∀ x ∈ D, L ≤ G x)
    (hRel : ∀ x ∈ D, |F x-G x-J| ≤ q*(G x-B))
    (hZero : ∃ x ∈ D, G x = L ∧ M ≤ F x)
    (hFinite : ∀ η > 0, ∃ x ∈ D, F x ≤ M+η) {x : X} (hx : x ∈ D) :
    (1-q)*(G x-L)-2*q*(L-B) ≤ F x-M ∧
      F x-M ≤ (1+q)*(G x-L)+2*q*(L-B) := by
  obtain ⟨hLow,hHigh⟩ := centered_infima_bracket hq hLower hRel hZero hFinite
  obtain ⟨hl,hh⟩ := abs_le.mp (hRel x hx)
  constructor <;> nlinarith only [hLow,hHigh,hl,hh]

private theorem centered_transfer_errors {I : Type*} {l : Filter I} {actual model gap q s : I → ℝ} {k : ℝ}
    (hq : Tendsto q l (𝓝 0))
    (hGap : Tendsto (fun x => gap x / s x) l (𝓝 k))
    (hScale : ∀ᶠ x in l, 0 < s x)
    (hNonneg : ∀ᶠ x in l, 0 ≤ actual x ∧ 0 ≤ model x)
    (hRel : ∀ᶠ x in l, (1-q x)*model x - 2*q x*gap x ≤ actual x ∧
      actual x ≤ (1+q x)*model x + 2*q x*gap x) :
    Tendsto (fun x => actual x / s x) l (𝓝 0) ↔
      Tendsto (fun x => model x / s x) l (𝓝 0) := by
  have hErr : Tendsto (fun x => 2*q x*(gap x/s x)) l (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (hq.const_mul 2).mul hGap
  have hRel' : ∀ᶠ x in l, (1-q x)*(model x/s x) - 2*q x*(gap x/s x) ≤ actual x/s x ∧
      actual x/s x ≤ (1+q x)*(model x/s x) + 2*q x*(gap x/s x) := by
    filter_upwards [hRel,hScale] with x hx hs
    constructor
    · have h := div_le_div_of_nonneg_right hx.1 hs.le
      simpa only [sub_div,mul_div_assoc] using h
    · have h := div_le_div_of_nonneg_right hx.2 hs.le
      simpa only [add_div,mul_div_assoc] using h
  constructor
  · intro h
    have hSmall := hq.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/2))
    have hUpper := (h.add hErr).const_mul 2
    rw [add_zero,mul_zero] at hUpper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
    · filter_upwards [hNonneg,hScale] with x hx hs
      exact div_nonneg hx.2 hs.le
    · filter_upwards [hNonneg,hScale,hRel',hSmall] with x hn hs hr hq
      have h := mul_le_mul_of_nonneg_right (show (1:ℝ)/2 ≤ 1-q x by linarith) (div_nonneg hn.2 hs.le)
      linarith only [h,hr.1]
  · intro h
    have hUpper := ((hq.const_add 1).mul h).add hErr
    rw [mul_zero, add_zero] at hUpper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_
      (hRel'.mono fun _ hx => hx.2)
    filter_upwards [hNonneg,hScale] with x hx hs
    exact div_nonneg hx.1 hs.le

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedJointCurvatureLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureOuterCurvatureLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedHessianCapExpansion

private theorem zero_cap_depth_sublevel {a b g : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hg : 0 ≤ g)
    {p : Sample} (hp : p ∈ cappedUnitDirections)
    (hGrowth : 2*((1-p.1.1)+(1-p.1.2))+4*(p.2.1+p.2.2)^2 ≤
      lineHessian (limitingCost 1 0 0) p.1 p.2-4)
    (hSublevel : hess a b g p ≤ 5*a) : (1:ℝ)/2 ≤ p.1.1 := by
  have hh : normalizeCost 1 0 0 0 = limitingCost 1 0 0 := by
    funext x
    simp only [normalizeCost,limitingCost,zero_mul,sub_zero,one_mul,zero_div,add_zero]
    ring_nf
  have hCap : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hSplit := normalized_weight_reduction_hessian (α := a) (β := b) (γ := g) hCap hp.1 p.2
  rw [weighted_anchor_outer_hessian hCap hp.1, hh, ← limitingHessian_eq hp.1,
    ← limitingHessian_eq hp.1] at hSplit
  simp only [zero_pow (by decide : (3:ℕ) ≠ 0), mul_zero, zero_mul, add_zero] at hSplit
  have hOut : 0 ≤ lineHessian (limitingCost 0 0 1) p.1 p.2 := by
    have h := normalizedOuter_hessian_floor_extended (γ := 1) (by norm_num)
      hCap ⟨hp.1.1.le,hp.1.2.1,hp.1.2.2⟩ p.2
    rw [← normalizeCost_pureOuter, ← limitingHessian_eq hp.1] at h
    have hv := hp.1.1.trans hp.1.2.1
    have hg := sub_pos.mpr hp.1.2.1
    have hd : 0 ≤ euclideanSquare p.2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    exact (by positivity : 0 ≤ 3*(1:ℝ)*euclideanSquare p.2/(8*p.1.2^2*(p.1.2-p.1.1))).trans h
  have hGrowth' : 4+2*(1-p.1.1) ≤ lineHessian (limitingCost 1 0 0) p.1 p.2 := by
    linarith only [hGrowth, hp.1.2.2, sq_nonneg (p.2.1+p.2.2)]
  have hFloor : a*(4+2*(1-p.1.1)) ≤ hess a b g p := by
    rw [hess, hSplit]
    have hA := mul_le_mul_of_nonneg_left hGrowth' ha.le
    have hu := hp.1.2.1.le.trans hp.1.2.2
    have hPos : 0 ≤ lineHessian (limitingCost 1 0 0) p.1 p.2 := by linarith only [hGrowth',hu]
    nlinarith only [hA, mul_nonneg hb hPos, mul_nonneg (add_nonneg hb hg) hOut]
  have hBound := (mul_le_mul_iff_right₀ ha).mp (hFloor.trans (by simpa [mul_comm] using hSublevel))
  linarith only [hBound]
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedNearMinimizerLocalization
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeakOuterCurvatureLimit

private theorem transfer_from_centered_comparison {a : ℝ} (ha : 0 < a)
    (t cap : ℝ → ℝ)
    (hT : ∀ᶠ e : ℝ in 𝓝[>] 0, t e ∈ Icc 0 1)
    (hC : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < cap e)
    (hCap : Tendsto cap (𝓝[>] 0) (𝓝 0)) :
    let b := fun e => a*e*t e
    let g := fun e => a*e*(1-t e)
    let F := fun e (p : Sample) => lineHessian (normalizeCost a (b e) (g e) (cap e)) p.1 p.2
    let G := fun e => hess a (b e) (g e)
    let M := fun e => (cap e)^5 * optimalPhysicalModulus a (b e) (g e) (cap e)
    let L := fun e => sInf (G e '' cappedUnitDirections)
    let B := fun e => 4*(a+b e)
    let D := {p : Sample | p ∈ cappedUnitDirections ∧ (1:ℝ)/3 ≤ p.1.1}
    ∀ {C : ℝ} {J : ℝ → ℝ}, 0 ≤ C →
      (∀ᶠ e : ℝ in 𝓝[>] 0, ∀ p ∈ D, |F e p-G e p-J e| ≤ C*cap e*(G e p-B e)) →
      (∀ᶠ e : ℝ in 𝓝[>] 0, ∀ p ∈ cappedUnitDirections, G e p ≤ 5*a → p ∈ D) →
      (∀ᶠ e : ℝ in 𝓝[>] 0,
        |M e - L e - J e| ≤ C * cap e * (L e - B e) ∧
        ∀ p ∈ D,
          (1 - C * cap e) * (G e p - L e) - 2 * (C * cap e) * (L e - B e) ≤ F e p - M e ∧
          F e p - M e ≤ (1 + C * cap e) * (G e p - L e) + 2 * (C * cap e) * (L e - B e)) ∧
      (∃ K ≥ 0, ∀ᶠ e : ℝ in 𝓝[>] 0, |M e-L e-J e| ≤ K*cap e*fourthRoot e) ∧
      ∀ p : ℝ → Sample, (∀ᶠ e : ℝ in 𝓝[>] 0, p e ∈ cappedUnitDirections) →
        (Tendsto (fun e => (F e (p e)-M e)/fourthRoot e) (𝓝[>] 0) (𝓝 0) ↔
          Tendsto (fun e => (G e (p e)-L e)/fourthRoot e) (𝓝[>] 0) (𝓝 0)) := by
  intro b g F G M L B D C J hC₀ hCmp hZeroDepth
  let l := 𝓝[>] (0:ℝ)
  let q := fun e => C*cap e
  have hQ : Tendsto q l (𝓝 0) := by simpa [q] using hCap.const_mul C
  have hE : ∀ᶠ e : ℝ in l, 0 < e := self_mem_nhdsWithin
  have hS : ∀ᶠ e : ℝ in l, 0 < fourthRoot e := hE.mono fun _ h => fourthRoot_pos h
  have hs : Tendsto fourthRoot l (𝓝 0) := fourthRoot_tendsto.mono_right nhdsWithin_le_nhds
  have hW : ∀ᶠ e in l, 0 ≤ b e ∧ 0 ≤ g e ∧ 0 < b e+g e := by
    filter_upwards [hE,hT] with e he ht
    have hb := mul_nonneg (mul_nonneg ha.le he.le) ht.1
    have hg := mul_nonneg (mul_nonneg ha.le he.le) (sub_nonneg.mpr ht.2)
    have heq : b e+g e = a*e := by dsimp [b,g]; ring
    exact ⟨hb,hg,heq ▸ mul_pos ha he⟩
  have hSmall : ∀ᶠ e in l, cap e ∈ Ioc (0:ℝ) (1/2) := by
    have h := hCap.eventually (Iic_mem_nhds (by norm_num : (0:ℝ)<1/2))
    filter_upwards [h,hC] with e h hc using ⟨hc,h⟩
  have hCapDomain : ∀ᶠ e in l, cap e ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [hSmall] with e h using ⟨h.1,h.2.trans (by norm_num)⟩
  obtain ⟨hLV,hMV⟩ := joint_curvature_limit ha t cap hT hC hCap
  change Tendsto (fun e => (L e/a-4)/fourthRoot e) l (𝓝 ((40/3)*r₀)) at hLV
  change Tendsto (fun e => (M e-L e)/(a*cap e)) l (𝓝 (1/2)) at hMV
  have hL4 : Tendsto L l (𝓝 (4*a)) := by
    have h := ((hLV.mul hs).add_const 4).mul_const a
    rw [mul_zero,zero_add] at h
    refine h.congr' ?_
    filter_upwards [hS] with e he
    field_simp [ha.ne',he.ne']
    ring
  have hM4 : Tendsto M l (𝓝 (4*a)) := by
    have h := (hMV.mul (hCap.const_mul a)).add hL4
    rw [mul_zero,mul_zero,zero_add] at h
    refine h.congr' ?_
    filter_upwards [hC] with e he
    exact (by rw [div_mul_cancel₀ _ (mul_pos ha he).ne',sub_add_cancel])
  have hGap : Tendsto (fun e => (L e-B e)/fourthRoot e) l (𝓝 (a*((40/3)*r₀))) := by
    have hB := (effective_weight_scale hT).2.const_mul (4*a)
    rw [mul_zero] at hB
    have h := (hLV.const_mul a).sub hB
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hS] with e he
    dsimp [b,B]
    field_simp [ha.ne',he.ne']
    ring
  have hFloor : ∀ᶠ e in l, ∀ p ∈ cappedUnitDirections,
      3*a/(4*p.1.1^2*p.1.2) ≤ F e p := by
    filter_upwards [hW,hSmall] with e hw hc
    intro p hp
    exact finite_cap_anchor_floor ha hw.1 hw.2.1 hw.2.2 hc hp.1 hp.2
  have hBddF : ∀ᶠ e in l, BddBelow (F e '' cappedUnitDirections) := by
    filter_upwards [hFloor] with e hF
    refine ⟨0, ?_⟩
    rintro _ ⟨p,hp,rfl⟩
    have hu := hp.1.1
    have hv := hu.trans hp.1.2.1
    exact (by positivity : 0 ≤ 3*a/(4*p.1.1^2*p.1.2)).trans (hF p hp)
  have hLowerF : ∀ᶠ e in l, ∀ p ∈ cappedUnitDirections, M e ≤ F e p := by
    filter_upwards [hBddF,hCapDomain] with e hBdd hc
    intro p hp
    change cap e ^ 5 * optimalPhysicalModulus a (b e) (g e) (cap e) ≤ _
    rw [physicalModulus_eq_hessian_inf hc hBdd]
    exact csInf_le hBdd ⟨p,hp,rfl⟩
  obtain ⟨Ledge,hEdge,_⟩ := weak_gap_application ha t hT
  have hLeast : ∀ᶠ e in l, IsLeast (G e '' cappedUnitDirections) (Ledge e) := by
    filter_upwards [hE,hT] with e he ht
    obtain ⟨hMin,hStrict⟩ := hEdge e he ht
    obtain ⟨p,hp,hpEq⟩ := hMin.1
    refine ⟨⟨p,hp.1,hpEq⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rcases lt_or_eq_of_le hz.1.2.2 with hlt | heq
    · exact (hStrict z hz hlt).le
    · exact hMin.2 ⟨z,⟨hz,heq⟩,rfl⟩
  have hGLower : ∀ᶠ e in l, ∀ p ∈ cappedUnitDirections, L e ≤ G e p := by
    filter_upwards [hLeast] with e hg
    intro p hp
    exact hg.csInf_eq.trans_le (hg.2 ⟨p,hp,rfl⟩)
  have hZeroTrial : ∀ᶠ e in l, ∃ p ∈ D, G e p = L e ∧ M e ≤ F e p := by
    have hL5 := hL4.eventually (Iic_mem_nhds (show 4*a<5*a by linarith))
    filter_upwards [hLeast,hL5,hLowerF,hZeroDepth] with e hMin hL5 hLow hDepth
    obtain ⟨p,hp,hEq⟩ := hMin.1
    have hValue : G e p = L e := hEq.trans hMin.csInf_eq.symm
    exact ⟨p,hDepth p hp (hValue ▸ hL5),hValue,hLow p hp⟩
  have hFiniteTrial : ∀ᶠ e in l, ∀ η > 0, ∃ p ∈ D, F e p ≤ M e+η := by
    have hFive := (hM4.add (hs.pow 2)).eventually (Iic_mem_nhds
      (by norm_num; linarith : 4*a+(0:ℝ)^2 < 5*a))
    filter_upwards [hFive,hFloor,hCapDomain,hBddF,hS] with e hFive hFloor hc hBdd hs
    intro η hη
    have hTol : 0 < min η (fourthRoot e ^ 2) := lt_min hη (sq_pos_of_pos hs)
    obtain ⟨p,hp,hErr⟩ := physicalModulus_has_approximate_hessian_minimum hc hTol hBdd
    have hErr' : F e p < M e + min η (fourthRoot e ^ 2) := hErr
    have hBound : F e p ≤ 5*a :=
      hErr'.le.trans ((add_le_add_right (min_le_right _ _) _).trans hFive)
    exact ⟨p,⟨hp,depth_one_third_of_floor ha hp.1 ((hFloor _ hp).trans hBound)⟩,
      hErr'.le.trans (add_le_add_right (min_le_left _ _) _)⟩
  have hSmallQ := hQ.eventually (Iic_mem_nhds (by norm_num : (0:ℝ)<1))
  have hBracket : ∀ᶠ e in l, |M e-L e-J e| ≤ q e*(L e-B e) := by
    filter_upwards [hCmp,hSmallQ,hGLower,hZeroTrial,hFiniteTrial] with e hCmp hQ hLow hZero hFinite
    have ⟨hl,hh⟩ := centered_infima_bracket hQ (fun p hp => hLow p hp.1) hCmp hZero hFinite
    exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hh]⟩
  have hPointwise : ∀ᶠ e in l, ∀ p ∈ D,
      (1 - q e) * (G e p - L e) - 2 * q e * (L e - B e) ≤ F e p - M e ∧
      F e p - M e ≤ (1 + q e) * (G e p - L e) + 2 * q e * (L e - B e) := by
    filter_upwards [hCmp,hSmallQ,hGLower,hZeroTrial,hFiniteTrial] with e hc hq hl hz hf
    intro p hp
    exact centered_pointwise_errors hq (fun x hx => hl x hx.1) hc hz hf hp
  let K₀ := max 0 (a*((40/3)*r₀)) + 1
  have hK₀ : 0 ≤ K₀ := add_nonneg (le_max_left _ _) zero_le_one
  have hGapBound := hGap.eventually (Iic_mem_nhds
    (show a*((40/3)*r₀) < K₀ by dsimp [K₀]; linarith [le_max_right 0 (a*((40/3)*r₀))]))
  refine ⟨?_, ⟨C*K₀,mul_nonneg hC₀ hK₀,?_⟩, ?_⟩
  · filter_upwards [hBracket,hPointwise] with e he hp using ⟨he,hp⟩
  · filter_upwards [hS,hC,hBracket,hGapBound] with e hs hc hB hG
    have hG' := (div_le_iff₀ hs).mp hG
    calc
      _ ≤ C * cap e * (L e - B e) := hB
      _ ≤ C * cap e * (K₀ * fourthRoot e) :=
        mul_le_mul_of_nonneg_left hG' (mul_nonneg hC₀ hc.le)
      _ = C * K₀ * cap e * fourthRoot e := by ring
  intro p hP
  have hBounds (hD : ∀ᶠ e in l, p e ∈ D) :
      Tendsto (fun e => (F e (p e)-M e)/fourthRoot e) l (𝓝 0) ↔
        Tendsto (fun e => (G e (p e)-L e)/fourthRoot e) l (𝓝 0) := by
    apply centered_transfer_errors hQ hGap hS
    · filter_upwards [hP,hLowerF,hGLower] with e hp hf hg
      exact ⟨sub_nonneg.mpr (hf (p e) hp),sub_nonneg.mpr (hg (p e) hp)⟩
    · filter_upwards [hD,hPointwise] with e hp hPoint using hPoint _ hp
  constructor
  · intro hNear
    have hF : Tendsto (fun e => F e (p e)) l (𝓝 (4*a)) := by
      have h := (hNear.mul hs).add hM4
      rw [zero_mul,zero_add] at h
      exact h.congr' (hS.mono fun e hs => by rw [div_mul_cancel₀ _ hs.ne',sub_add_cancel])
    have hD : ∀ᶠ e in l, p e ∈ D := by
      have hFive := hF.eventually (Iic_mem_nhds (show 4*a<5*a by linarith))
      filter_upwards [hP,hFive,hFloor] with e hp hf hFloor
      exact ⟨hp,depth_one_third_of_floor ha hp.1 ((hFloor _ hp).trans hf)⟩
    exact (hBounds hD).mp hNear
  · intro hNear
    have hG : Tendsto (fun e => G e (p e)) l (𝓝 (4*a)) := by
      have h := (hNear.mul hs).add hL4
      rw [zero_mul,zero_add] at h
      exact h.congr' (hS.mono fun e hs => by rw [div_mul_cancel₀ _ hs.ne',sub_add_cancel])
    have hD : ∀ᶠ e in l, p e ∈ D := by
      have hFive := hG.eventually (Iic_mem_nhds (show 4*a<5*a by linarith))
      filter_upwards [hP,hFive,hZeroDepth] with e hp hFive hBox
      exact hBox _ hp hFive
    exact (hBounds hD).mpr hNear

private theorem centered_comparison_paths {a : ℝ} (ha : 0 < a) (t cap : ℝ → ℝ)
    (hT : ∀ᶠ e : ℝ in 𝓝[>] 0, t e ∈ Icc 0 1)
    (hC : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < cap e)
    (hCap : Tendsto cap (𝓝[>] 0) (𝓝 0)) :
    let b := fun e => a*e*t e
    let g := fun e => a*e*(1-t e)
    let F := fun e (p : Sample) => lineHessian (normalizeCost a (b e) (g e) (cap e)) p.1 p.2
    let G := fun e => hess a (b e) (g e)
    let M := fun e => (cap e)^5 * optimalPhysicalModulus a (b e) (g e) (cap e)
    let L := fun e => sInf (G e '' cappedUnitDirections)
    let B := fun e => 4 * (a + b e)
    let D := {p : Sample | p ∈ cappedUnitDirections ∧ (1:ℝ) / 3 ≤ p.1.1}
    let J := fun e => capSmoothCornerCorrection a (b e) (cap e)
    (∃ C ≥ 0,
      (∀ᶠ e : ℝ in 𝓝[>] 0,
        |M e - L e - J e| ≤ C * cap e * (L e - B e) ∧
        ∀ p ∈ D,
          (1 - C * cap e) * (G e p - L e) - 2 * (C * cap e) * (L e - B e) ≤ F e p - M e ∧
          F e p - M e ≤ (1 + C * cap e) * (G e p - L e) + 2 * (C * cap e) * (L e - B e))) ∧
    (∃ K ≥ 0, ∀ᶠ e : ℝ in 𝓝[>] 0, |M e - L e - J e| ≤ K * cap e * fourthRoot e) ∧
      ∀ p : ℝ → Sample, (∀ᶠ e : ℝ in 𝓝[>] 0, p e ∈ cappedUnitDirections) →
        (Tendsto (fun e => (F e (p e)-M e)/fourthRoot e) (𝓝[>] 0) (𝓝 0) ↔
          Tendsto (fun e => (G e (p e)-L e)/fourthRoot e) (𝓝[>] 0) (𝓝 0)) := by
  intro b g F G M L B D J
  obtain ⟨C, hC₀, hRel⟩ := centered_hessian_comparison
  suffices h :
      (∀ᶠ e : ℝ in 𝓝[>] 0, |M e - L e - J e| ≤ C * cap e * (L e - B e) ∧
        ∀ p ∈ D,
          (1 - C * cap e) * (G e p - L e) - 2 * (C * cap e) * (L e - B e) ≤ F e p - M e ∧
          F e p - M e ≤ (1 + C * cap e) * (G e p - L e) + 2 * (C * cap e) * (L e - B e)) ∧
      (∃ K ≥ 0, ∀ᶠ e : ℝ in 𝓝[>] 0, |M e - L e - J e| ≤ K * cap e * fourthRoot e) ∧
      ∀ p : ℝ → Sample, (∀ᶠ e : ℝ in 𝓝[>] 0, p e ∈ cappedUnitDirections) →
        (Tendsto (fun e => (F e (p e)-M e)/fourthRoot e) (𝓝[>] 0) (𝓝 0) ↔
          Tendsto (fun e => (G e (p e)-L e)/fourthRoot e) (𝓝[>] 0) (𝓝 0)) from
    ⟨⟨C, hC₀, h.1⟩, h.2⟩
  apply transfer_from_centered_comparison ha t cap hT hC hCap (C := C) hC₀
  · have hSmall := hCap.eventually (Iic_mem_nhds (by norm_num : (0:ℝ)<1/2))
    filter_upwards [hT,hC,hSmall,self_mem_nhdsWithin (s := Ioi (0:ℝ))]
      with e ht hc hs he
    have hb : 0 ≤ b e := mul_nonneg (mul_nonneg ha.le he.le) ht.1
    have hg : 0 ≤ g e := mul_nonneg (mul_nonneg ha.le he.le) (sub_nonneg.mpr ht.2)
    intro p hp
    exact hRel ha.le hb hg ⟨hc.le,hs⟩ hp.1.1 hp.2 hp.1.2
  · filter_upwards [hT,self_mem_nhdsWithin (s := Ioi (0:ℝ))] with e ht he
    have hb : 0 ≤ b e := mul_nonneg (mul_nonneg ha.le he.le) ht.1
    have hg : 0 ≤ g e := mul_nonneg (mul_nonneg ha.le he.le) (sub_nonneg.mpr ht.2)
    intro p hp hv
    have hGrowth := anchor_corner_growth hp.1.1 hp.1.2.1.le hp.1.2.2 hp.2
    exact ⟨hp,(by norm_num : (1:ℝ)/3 ≤ 1/2).trans (zero_cap_depth_sublevel ha hb hg hp hGrowth hv)⟩

/-- The centered curvature and near-minimizer geometry for an arbitrary shrinking cap. -/
theorem weighted_shrinking_cap_localization :
    let readGap := fun p : Sample => p.1.2 - p.1.1
    ∀ {a : ℝ}, 0 < a → ∀ t cap : ℝ → ℝ,
    (∀ᶠ e : ℝ in 𝓝[>] 0, t e ∈ Icc 0 1) →
    (∀ᶠ e : ℝ in 𝓝[>] 0, 0 < cap e) →
    Tendsto cap (𝓝[>] 0) (𝓝 0) →
    let b := fun e => a*e*t e
    let g := fun e => a*e*(1-t e)
    let F := fun e (p : Sample) => lineHessian (normalizeCost a (b e) (g e) (cap e)) p.1 p.2
    let M := fun e => (cap e)^5 * optimalPhysicalModulus a (b e) (g e) (cap e)
    let G := fun e => hess a (b e) (g e)
    let L := fun e => sInf (G e '' cappedUnitDirections)
    let B := fun e => 4 * (a + b e)
    let D := {p : Sample | p ∈ cappedUnitDirections ∧ (1:ℝ) / 3 ≤ p.1.1}
    let J := fun e => capSmoothCornerCorrection a (b e) (cap e)
    (∃ C ≥ 0,
      (∀ᶠ e : ℝ in 𝓝[>] 0,
        |M e - L e - J e| ≤ C * cap e * (L e - B e) ∧
        ∀ p ∈ D,
          (1 - C * cap e) * (G e p - L e) - 2 * (C * cap e) * (L e - B e) ≤ F e p - M e ∧
          F e p - M e ≤ (1 + C * cap e) * (G e p - L e) + 2 * (C * cap e) * (L e - B e))) ∧
    (∃ K ≥ 0, ∀ᶠ e : ℝ in 𝓝[>] 0, |M e - L e - J e| ≤ K * cap e * fourthRoot e) ∧
      ∀ p : ℝ → Sample, (∀ᶠ e : ℝ in 𝓝[>] 0, p e ∈ cappedUnitDirections) →
        (Tendsto (fun e => (F e (p e)-M e)/fourthRoot e) (𝓝[>] 0) (𝓝 0) ↔
          Tendsto (fun e => (1-(p e).1.2)/fourthRoot e) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun e => readGap (p e)/fourthRoot e) (𝓝[>] 0) (𝓝 r₀) ∧
          Tendsto (fun e => ((p e).2.1+(p e).2.2)^2/fourthRoot e) (𝓝[>] 0) (𝓝 0)) := by
  intro readGap a ha t cap hT hC hCap b g F M G L B D J
  obtain ⟨hQuantitative,hValue,hCmp⟩ := centered_comparison_paths ha t cap hT hC hCap
  refine ⟨hQuantitative, hValue, ?_⟩
  intro p hp
  have he : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  have hS : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < fourthRoot e := he.mono fun _ h => fourthRoot_pos h
  have hs : Tendsto fourthRoot (𝓝[>] (0:ℝ)) (𝓝 0) :=
    fourthRoot_tendsto.mono_right nhdsWithin_le_nhds
  have hB : ∃ B, ∀ᶠ e : ℝ in 𝓝[>] 0, fourthRoot e/fourthRoot e ≤ B :=
    ⟨1, hS.mono fun _ he => (div_self he.ne').le⟩
  have hSmall := (centered_comparison_paths ha t fourthRoot hT hS hs).2.2 p hp
  have hLocal := (weighted_near_minimizer_localization ha t fourthRoot hT).2 hS hB p hp
  exact (hCmp p hp).trans (hSmall.symm.trans hLocal)

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedShrinkingCapLocalization
