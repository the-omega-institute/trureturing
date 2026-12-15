/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDeficit
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDeficit
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform upper-depth deficit and the critical-window limit at moving-cap contact. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlope

/-! The minimizing upper depth across the contact threshold. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDeficit

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapWeakGap FixedCapAnchorRadial SignedDirectionGain WeightedCappedLimit QuarticDepthInfima
open JointDirectionReduction ContactProfile ContactCurve ContactSlope

noncomputable section

set_option maxHeartbeats 1000000 in
/-- Every actual minimizing Hessian pair gives an attained minimum of the local reduced profile. -/
theorem moving_reduced_minimizer {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (p.1^5) (capAt rho p)) y.1 y.2
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    let F (p x : ℝ × ℝ) := movingJointProfile rho (p.1,p.2,x)
    ∃ δ₀ > 0, ∀ δ ∈ Ioc (0 : ℝ) δ₀,
      ∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∀ y ∈ cappedUnitDirections, H p y = Q p →
          let z := scaledDepth p.1 y.1
          let B := Metric.ball (k,k) δ ∩ {x : ℝ × ℝ | x.1 ≤ x.2}
          z ∈ B ∧ Q p = diagonalCurvature (capAt rho p) (1-p.1*p.2) + p.1^2*F p z ∧
            IsMinOn (F p) B z := by
  intro H Q F
  obtain ⟨hρ,_,_,_,hk,_⟩ := moving_stationary_branch hRoot hkDef
  let o : (ℝ × ℝ) × (ℝ × ℝ) := ((0,k),(k,k))
  let sep (v : (ℝ × ℝ) × (ℝ × ℝ)) := jointSeparation (capAt rho v.1) (v.1.1,v.2)
  obtain ⟨_,hSepC,hSepPos,_⟩ := moving_joint_profile_extension (w := k) (q := k) hρ hk.ne'
  let lift (v : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ × ℝ × ℝ := (v.1.1,v.1.2,v.2)
  have hLift : ContinuousAt lift o := by unfold lift; fun_prop
  have hSep : ContinuousAt sep o :=
    (show ContinuousAt ((fun p : ℝ × ℝ × ℝ × ℝ => jointSeparation (movingCap rho p)
      (p.1,p.2.2)) ∘ lift) o from hSepC.continuousAt.comp_of_eq hLift rfl)
  have hR : ∀ᶠ v : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 o,
      0 < v.2.1 ∧ v.1.1*(v.2.1+v.2.2) < 1 := by
    have h : ContinuousAt (fun v : (ℝ × ℝ) × (ℝ × ℝ) => v.1.1*(v.2.1+v.2.2)) o := by
      fun_prop
    exact ((continuous_fst.comp continuous_snd).continuousAt.eventually (Ioi_mem_nhds hk)).and
      (h.eventually (Iio_mem_nhds (show o.1.1*(o.2.1+o.2.2)<1 by simp [o])))
  obtain ⟨δ₀,hδ₀,hBox⟩ := Metric.eventually_nhds_iff_ball.mp
    (hR.and (hSep.eventually (Ioi_mem_nhds (show 0 < sep o from hSepPos))))
  refine ⟨δ₀,hδ₀,?_⟩
  intro δ hδ
  have hSub := moving_sublevels_localize hRoot δ hδ.1
  rw [← hkDef] at hSub
  filter_upwards [Metric.ball_mem_nhds (0,k) hδ₀,capAt_admissible (k := k) hρ,hSub] with
    p hp hCap hLoc
  intro ht y hy hValue
  let z := scaledDepth p.1 y.1
  let c := capAt rho p
  let B := Metric.ball (k,k) δ ∩ {x : ℝ × ℝ | x.1 ≤ x.2}
  let V (x : ℝ × ℝ) := diagonalCurvature c (1-p.1*p.2) + p.1^2*F p x
  have hz : z ∈ B := ⟨hLoc ht y hy (by
    change H p y < Q p + p.1^5
    rw [hValue]
    exact lt_add_of_pos_right _ (pow_pos ht 5)), scaledDepth_feasible ht hy.1⟩
  have hProd : c*(1-p.1*p.2) = rho := div_mul_cancel₀ _ hCap.2.ne'
  have hReduced (x : ℝ × ℝ) (hx : x ∈ B) :=
    let h := hBox (p,x) (by
      rw [Metric.mem_ball,Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hp) ((Metric.mem_ball.mp hx.1).trans_le hδ.2))
    let hDepth := depthTriangle_of_scaled ht h.1.1 hx.2 h.1.2
    And.intro hDepth (reduced_moving_exact hCap.1 ht hCap.2 hρ.2 hProd hRoot h.1.1 hDepth h.2)
  have hBdd : BddBelow (H p '' cappedUnitDirections) := hessian_bddBelow hRoot hCap.1 ht
  have hQle (x : ℝ × ℝ) (hx : x ∈ B) : Q p ≤ V x := by
    obtain ⟨hDepth,hUnit,hCost,_⟩ := hReduced x hx
    let d := movingJointDirection rho c p.2 (p.1,x)
    have hPoint : (depths (p.1,x),d) ∈ cappedUnitDirections := ⟨hDepth,hUnit⟩
    exact (csInf_le hBdd ⟨(depths (p.1,x),d),hPoint,rfl⟩).trans hCost.le
  have hZle : V z ≤ Q p := by
    rw [← hValue]
    change V z ≤ lineHessian (normalizeCost 1 0 (p.1^5) c) y.1 y.2
    rw [← scaledDepth_inverse ht.ne' y.1]
    exact ((hReduced z hz).2.2.2 y.2 hy.2).1
  refine ⟨hz,le_antisymm (hQle z hz) hZle,?_⟩
  intro x hx
  exact le_of_mul_le_mul_left (le_of_add_le_add_left (hZle.trans (hQle x hx))) (pow_pos ht 2)

set_option maxHeartbeats 1000000 in
theorem interior_optimizer_depth {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    {s : ℝ × ℝ → ℝ × ℝ}
    (hUnique : ∀ᶠ v in 𝓝 ((0,k),(k,k)), movingGradient rho v = 0 ↔ s v.1 = v.2) :
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (p.1^5) (capAt rho p)) y.1 y.2
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
      ∀ y ∈ cappedUnitDirections, H p y = Q p → y.1.2 < 1 → y.1 = depths (p.1,s p) := by
  intro H Q
  obtain ⟨δ₀,hδ₀,hReduce⟩ := moving_reduced_minimizer hRoot hkDef
  obtain ⟨η,hη,hUniqueBall⟩ := Metric.eventually_nhds_iff_ball.mp hUnique
  let δ := min δ₀ η
  have hδ : δ ∈ Ioc 0 δ₀ := ⟨lt_min hδ₀ hη, min_le_left _ _⟩
  filter_upwards [Metric.ball_mem_nhds (0,k) hη,hReduce δ hδ] with p hp hLocal
  intro ht y hy hValue hFree
  let z := scaledDepth p.1 y.1
  let F (x : ℝ × ℝ) := movingJointProfile rho (p.1,p.2,x)
  obtain ⟨hz,_,hMin⟩ := hLocal ht y hy hValue
  have hGap : z.1 < z.2 := by
    change (y.1.2-y.1.1)/2/p.1 < (1-(y.1.1+y.1.2)/2)/p.1
    apply div_lt_div_of_pos_right _ ht
    linarith only [hFree]
  let K : Set (ℝ × ℝ) := Metric.ball (k,k) δ ∩ {x | x.1 < x.2}
  have hNear : K ∈ 𝓝 z := inter_mem (Metric.isOpen_ball.mem_nhds hz.1)
    ((isOpen_lt continuous_fst continuous_snd).mem_nhds hGap)
  have hMin : IsMinOn F K z := hMin.of_subset fun x hx =>
    ⟨hx.1, (show x.1 < x.2 from hx.2).le⟩
  have hPair : (p,z) ∈ Metric.ball ((0,k),(k,k)) η := by
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hp) ((Metric.mem_ball.mp hz.1).trans_le (min_le_right _ _))
  have hZero : movingGradient rho (p,z) = 0 :=
    depthGradient_eq_zero_iff.mpr (hMin.isLocalMin hNear).fderiv_eq_zero
  rw [(hUniqueBall _ hPair).mp hZero]
  exact (scaledDepth_inverse ht.ne' y.1).symm

theorem nearby_lower_cuts_eq {k : ℝ} {U V : ℝ → ℝ} (hU : Tendsto U (𝓝[>] 0) (𝓝 k))
    (hV : Tendsto V (𝓝[>] 0) (𝓝 k))
    (hCut : ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
      (p.2 ≤ U p.1 ↔ p.2 ≤ V p.1)) : U =ᶠ[𝓝[>] 0] V := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hLeft := (ht.prodMk_nhds hU).eventually hCut
  have hRight := (ht.prodMk_nhds hV).eventually hCut
  filter_upwards [hLeft,hRight,self_mem_nhdsWithin] with t hL hR ht'
  exact le_antisymm ((hL ht').mp le_rfl) ((hR ht').mpr le_rfl)

theorem positive_part_bounds {k ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffAt ℝ 1 g (0,k))
    (hTransverse : fderiv ℝ g (0,k) (0,1) = 1)
    {W : ℝ → ℝ} (hW : ContinuousAt W 0) (hW₀ : W 0 = k)
    (hRoot : ∀ᶠ t in 𝓝 0, g (t,W t) = 0) :
    ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ),
      (1-ε)*max 0 (p.2-W p.1) ≤ max 0 (g p) ∧
      max 0 (g p) ≤ (1+ε)*max 0 (p.2-W p.1) := by
  let D (p : ℝ × ℝ) := fderiv ℝ g p (0,1)
  have hD : ContinuousAt D (0,k) :=
    (hg.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have hEv : ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), D p ∈ Ioo (1-ε) (1+ε) := by
    apply hD.eventually
    change Ioo (1-ε) (1+ε) ∈ 𝓝 (fderiv ℝ g (0,k) (0,1))
    rw [hTransverse]
    exact Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨δ,hδ,hBox⟩ := Metric.eventually_nhds_iff_ball.mp
    (hEv.and ((hg.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)))
  have hT : Tendsto Prod.fst (𝓝 ((0,k) : ℝ × ℝ)) (𝓝 0) :=
    continuous_fst.continuousAt.tendsto
  have hWT : Tendsto W (𝓝 0) (𝓝 k) := hW₀ ▸ hW.tendsto
  filter_upwards [Metric.ball_mem_nhds ((0,k) : ℝ × ℝ) hδ,
    (hWT.comp hT).eventually (Metric.ball_mem_nhds k hδ),hT.eventually hRoot] with p hp hWp h0
  have hp₂ : p.2 ∈ Metric.ball k δ := by
    have hx := Metric.mem_ball.mp hp
    rw [Prod.dist_eq] at hx
    exact Metric.mem_ball.mpr ((le_max_right _ _).trans_lt hx)
  let f (x : ℝ) := g (p.1,x)
  have hSlice (x : ℝ) (hx : x ∈ Metric.ball k δ) :
      HasDerivAt f (D (p.1,x)) x ∧ D (p.1,x) ∈ Ioo (1-ε) (1+ε) := by
    have hP : (p.1,x) ∈ Metric.ball ((0,k) : ℝ × ℝ) δ := by
      rw [Metric.mem_ball,Prod.dist_eq]
      have hp' := Metric.mem_ball.mp hp
      rw [Prod.dist_eq] at hp'
      exact max_lt ((le_max_left _ _).trans_lt hp') (Metric.mem_ball.mp hx)
    have hLine : HasDerivAt (fun x : ℝ => (p.1,x)) (0,1) x :=
      (hasDerivAt_const x p.1).prodMk (hasDerivAt_id x)
    exact ⟨(hBox _ hP).2.hasFDerivAt.comp_hasDerivAt_of_eq x hLine rfl,(hBox _ hP).1⟩
  have hMVT {a b : ℝ} (ha : a ∈ Metric.ball k δ) (hb : b ∈ Metric.ball k δ) (hab : a < b) :
      ∃ d ∈ Ioo (1-ε) (1+ε), f b-f a = (b-a)*d := by
    have hSeg : Icc a b ⊆ Metric.ball k δ :=
      (convex_ball k δ).ordConnected.out ha hb
    obtain ⟨x,hx,he⟩ :=
      exists_hasDerivAt_eq_slope f (fun x => D (p.1,x)) hab
        (fun x hx => (hSlice x (hSeg hx)).1.continuousAt.continuousWithinAt)
        (fun x hx => (hSlice x (hSeg (Ioo_subset_Icc_self hx))).1)
    exact ⟨_, (hSlice x (hSeg (Ioo_subset_Icc_self hx))).2,
      (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he |>.symm.trans (mul_comm _ _)⟩
  rcases lt_trichotomy (W p.1) p.2 with h | h | h
  · obtain ⟨d,hd,he⟩ := hMVT hWp hp₂ h
    change g p-g (p.1,W p.1) = (p.2-W p.1)*d at he
    rw [h0,sub_zero] at he
    have hP : 0 < p.2-W p.1 := sub_pos.mpr h
    have hd₀ : 0 < d := by linarith only [hd.1,hε₁]
    rw [he,max_eq_right hP.le,max_eq_right (mul_nonneg hP.le hd₀.le)]
    constructor
    · simpa [mul_comm] using mul_le_mul_of_nonneg_left hd.1.le hP.le
    · simpa [mul_comm] using mul_le_mul_of_nonneg_left hd.2.le hP.le
  · have hz : g p = 0 := by
      have he : (p.1,W p.1) = p := Prod.ext rfl h
      rwa [he] at h0
    simp [hz, h]
  · obtain ⟨d,hd,he⟩ := hMVT hp₂ hWp h
    change g (p.1,W p.1)-g p = (W p.1-p.2)*d at he
    rw [h0,zero_sub] at he
    have hd₀ : 0 < d := by linarith only [hd.1,hε₁]
    have hg₀ : g p ≤ 0 := by
      have hp₀ := mul_nonneg (sub_nonneg.mpr h.le) hd₀.le
      rw [← he] at hp₀
      exact nonpos_of_neg_nonneg hp₀
    simp [max_eq_left (sub_nonpos.mpr h.le),max_eq_left hg₀]

private theorem contact_gap_rate {k : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffAt ℝ 2 g (0,k)) (hTransverse : fderiv ℝ g (0,k) (0,1) = 1)
    {W : ℝ → ℝ} (hW : ContDiffAt ℝ 1 W 0) (hW₀ : W 0 = k)
    (hRoot : ∀ᶠ t in 𝓝 0, g (t,W t) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), W p.1 < p.2 →
      |g p - (p.2-W p.1)| ≤ C*(|p.1|+|p.2-k|)*(p.2-W p.1) := by
  let D (p : ℝ × ℝ) := fderiv ℝ g p (0,1)
  have hD : ContDiffAt ℝ 1 D (0,k) :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  obtain ⟨K,V,hV,hLip⟩ := hD.exists_lipschitzOnWith
  obtain ⟨J,U,hU,hWLip⟩ := hW.exists_lipschitzOnWith
  have hVEvent : ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), p ∈ V := hV
  obtain ⟨δ,hδ,hBox⟩ := Metric.eventually_nhds_iff_ball.mp
    (hVEvent.and ((hg.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)))
  have hBase : (0,k) ∈ V := mem_of_mem_nhds hV
  have hWBase : 0 ∈ U := mem_of_mem_nhds hU
  have hT : Tendsto Prod.fst (𝓝 ((0,k) : ℝ × ℝ)) (𝓝 0) :=
    continuous_fst.continuousAt.tendsto
  have hWT : Tendsto W (𝓝 0) (𝓝 k) := hW₀ ▸ hW.continuousAt.tendsto
  refine ⟨K*(1+J), by positivity, ?_⟩
  filter_upwards [Metric.ball_mem_nhds ((0,k) : ℝ × ℝ) hδ,
    (hWT.comp hT).eventually (Metric.ball_mem_nhds k hδ), hT.eventually hU,
    hT.eventually hRoot] with p hp hWp hpU h0
  intro hlt
  have hp' := Metric.mem_ball.mp hp
  rw [Prod.dist_eq] at hp'
  have hp₂ : p.2 ∈ Metric.ball k δ :=
    Metric.mem_ball.mpr ((le_max_right _ _).trans_lt hp')
  have hSeg : Icc (W p.1) p.2 ⊆ Metric.ball k δ :=
    (convex_ball k δ).ordConnected.out hWp hp₂
  let f (x : ℝ) := g (p.1,x)
  have hPair (x : ℝ) (hx : x ∈ Metric.ball k δ) :
      (p.1,x) ∈ Metric.ball ((0,k) : ℝ × ℝ) δ := by
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt ((le_max_left _ _).trans_lt hp') (Metric.mem_ball.mp hx)
  have hSlice (x : ℝ) (hx : x ∈ Metric.ball k δ) : HasDerivAt f (D (p.1,x)) x := by
    have hLine : HasDerivAt (fun x : ℝ => (p.1,x)) (0,1) x :=
      (hasDerivAt_const x p.1).prodMk (hasDerivAt_id x)
    exact (hBox _ (hPair x hx)).2.hasFDerivAt.comp_hasDerivAt_of_eq x hLine rfl
  obtain ⟨x,hx,hSlope⟩ := exists_hasDerivAt_eq_slope f (fun x => D (p.1,x)) hlt
    (fun x hx => (hSlice x (hSeg hx)).continuousAt.continuousWithinAt)
    (fun x hx => hSlice x (hSeg (Ioo_subset_Icc_self hx)))
  have hEq : g p = (p.2-W p.1)*D (p.1,x) := by
    change D (p.1,x) = (g p-g (p.1,W p.1))/(p.2-W p.1) at hSlope
    rw [h0,sub_zero] at hSlope
    exact ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hSlope).symm.trans (mul_comm _ _)
  have hShift := hWLip.dist_le_mul p.1 hpU 0 hWBase
  rw [hW₀,Real.dist_eq,Real.dist_eq,sub_zero] at hShift
  have hCoord : |x-k| ≤ (J : ℝ)*|p.1|+|p.2-k| := by
    apply abs_le.mpr
    constructor
    · linarith only [hx.1, (abs_le.mp hShift).1, abs_nonneg (p.2-k)]
    · exact (sub_le_sub_right hx.2.le k).trans
        ((le_abs_self _).trans (le_add_of_nonneg_left (by positivity)))
  have hDist : dist (p.1,x) ((0,k) : ℝ × ℝ) ≤ (1+(J : ℝ))*(|p.1|+|p.2-k|) := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero]
    calc
      _ ≤ |p.1|+((J : ℝ)*|p.1|+|p.2-k|) :=
        max_le (le_add_of_nonneg_right (by positivity))
          (hCoord.trans (le_add_of_nonneg_left (abs_nonneg _)))
      _ ≤ _ := by
        rw [add_mul, one_mul, mul_add]
        linarith only [show 0 ≤ (J : ℝ)*|p.2-k| by positivity]
  have hRate := hLip.dist_le_mul (p.1,x)
    (hBox _ (hPair x (hSeg (Ioo_subset_Icc_self hx)))).1 (0,k) hBase
  change D (0,k) = 1 at hTransverse
  rw [Real.dist_eq,hTransverse] at hRate
  calc
    |g p-(p.2-W p.1)| = |D (p.1,x)-1| * (p.2-W p.1) := by
      rw [hEq, show (p.2-W p.1)*D (p.1,x)-(p.2-W p.1) =
        (D (p.1,x)-1)*(p.2-W p.1) by ring, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
    _ ≤ _ := by
      rw [mul_assoc (K : ℝ)]
      exact mul_le_mul_of_nonneg_right
        (hRate.trans (mul_le_mul_of_nonneg_left hDist K.2)) (sub_nonneg.mpr hlt.le)

private theorem scaledDepth_gap (t : ℝ) (y : ℝ × ℝ) :
    (scaledDepth t y).2-(scaledDepth t y).1 = (1-y.2)/t := by
  dsimp [scaledDepth]
  rw [← sub_div]
  congr 1
  ring

set_option maxHeartbeats 1000000 in
/-- The scaled gap of every capped attainer captures the moving feasible face to linear relative error. -/
theorem moving_cap_contact_face_rate :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, depth, direction) := input
      lineHessian (normalizeCost 1 0 weight cap) depth direction
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let M := -k^2 - (k^2*deriv (anchorScaleCoefficient rho) 1 +
      deriv (leadingGap rho) 1/k^3)/(2*radialCoefficient rho rho 1)
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,y.1,y.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ (W : ℝ → ℝ) (C : ℝ), W 0 = k ∧ HasDerivAt W M 0 ∧ ContDiffAt ℝ 2 W 0 ∧ 0 ≤ C ∧
      (∀ᶠ p in 𝓝 (0,k), 0 < p.1 → ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
        ∀ z ∈ cappedUnitDirections, H p z = Q p →
          z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      ∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∀ y ∈ cappedUnitDirections, H p y = Q p →
          let x := scaledDepth p.1 y.1
          |(x.2-x.1)-max 0 (p.2-W p.1)| ≤ C*(p.1+|p.2-k|)*max 0 (p.2-W p.1) := by
  intro readH rho hRoot k M H Q
  obtain ⟨_,hA,_,_,hk,hBalance,_,_,s,hs0,hs,hStat,hUnique,hZero⟩ :=
    moving_stationary_branch hRoot (k := k) rfl
  obtain ⟨U,hU0,hU,hRootU,hUOpt⟩ :=
    moving_contact_curve hRoot hk hA hBalance rfl hs0 hs hStat hUnique hZero
  obtain ⟨_,W,hW0,hW,hWM,hWOpt,_⟩ := moving_cap_contact_slope hRoot
  have hCut : ∀ᶠ p in 𝓝 (0,k), 0 < p.1 → (p.2 ≤ U p.1 ↔ p.2 ≤ W p.1) := by
    filter_upwards [hUOpt,hWOpt] with p hu hw
    intro ht
    obtain ⟨x,d,hxd,hValue,hActive,hClass⟩ := hu ht
    obtain ⟨x',d',hx'd',hValue',hActive',_⟩ := hw ht
    have he : x' = x := ((hClass (x',d') hx'd').mp hValue').1
    rw [he] at hActive'
    exact hActive.symm.trans hActive'
  change W 0 = k at hW0
  change HasDerivAt W M 0 at hWM
  have hUeq := nearby_lower_cuts_eq
    (hU0 ▸ hU.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hW0 ▸ hW.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hCut
  have hUeqOn : ∀ᶠ t : ℝ in 𝓝 0, 0 < t → U t = W t :=
    eventually_nhdsWithin_iff.mp hUeq
  let g (p : ℝ × ℝ) := (s p).2 - (s p).1
  have hg : ContDiffAt ℝ 2 g (0,k) := hs.snd.sub hs.fst
  have hT : fderiv ℝ g (0,k) (0,1) = 1 := by
    let j (w : ℝ) : ℝ × ℝ := (0,w)
    have hLine : HasDerivAt j (0,1) k :=
      (hasDerivAt_const k (0 : ℝ)).prodMk (hasDerivAt_id k)
    have hForm : g ∘ j =ᶠ[𝓝 k] (fun w => w-k) :=
      hZero.mono fun w hw => by simp [g,j,hw]
    exact ((hg.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq k hLine rfl).unique
      (((hasDerivAt_id (𝕜 := ℝ) k).sub_const k).congr_of_eventuallyEq hForm)
  have hUZero : ∀ᶠ t in 𝓝 0, g (t,U t) = 0 :=
    hRootU.mono fun _ hh => sub_eq_zero.mpr hh
  have hInterior := interior_optimizer_depth hRoot rfl hUnique
  have hExist : ∀ᶠ p in 𝓝 (0,k), 0 < p.1 → ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
      ∀ z ∈ cappedUnitDirections, H p z = Q p →
        z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1) :=
    hWOpt.mono fun p hp ht => by
      obtain ⟨x,d,hxd,hValue,hActive,hClass⟩ := hp ht
      refine ⟨(x,d),hxd,hValue,?_⟩
      intro z hz hVal
      have he := ((hClass z hz).mp hVal).1
      exact ⟨he,he ▸ hActive⟩
  obtain ⟨C,hC,hBound⟩ := contact_gap_rate hg hT (hU.of_le (by norm_num)) hU0 hUZero
  refine ⟨W,C,hW0,hWM,hW,hC,hExist,?_⟩
  filter_upwards [hBound,hUOpt,hInterior,
    (continuous_fst.continuousAt.tendsto (x := (0,k))).eventually hUeqOn] with
    p hBounds hOpt hInner hEq
  intro ht y hy hValue
  dsimp only
  rw [scaledDepth_gap]
  obtain ⟨x,d,_,_,hActive,hClass⟩ := hOpt ht
  have hDepth := ((hClass y hy).mp hValue).1
  rw [← hDepth, hEq ht] at hActive
  rw [hEq ht] at hBounds
  by_cases hContact : p.2 ≤ W p.1
  · simp [hActive.mpr hContact, max_eq_left (sub_nonpos.mpr hContact)]
  · have hyLt : y.1.2 < 1 := lt_of_le_of_ne hy.1.2.2 (mt hActive.mp hContact)
    have hActual := hInner ht y hy hValue hyLt
    have hDeficit : 1-y.1.2 = p.1 * g p := by
      rw [hActual]
      dsimp [depths,g]
      ring
    have hlt := lt_of_not_ge hContact
    rw [hDeficit, mul_comm p.1 (g p), mul_div_cancel_right₀ _ ht.ne',
      max_eq_right (sub_nonneg.mpr hlt.le)]
    simpa only [abs_of_pos ht] using hBounds hlt

set_option maxHeartbeats 1000000 in
private theorem moving_cap_deficit_bound {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) :
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let M := -k^2 - (k^2*deriv (anchorScaleCoefficient rho) 1 +
      deriv (leadingGap rho) 1/k^3)/(2*radialCoefficient rho rho 1)
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (p.1^5) (capAt rho p)) y.1 y.2
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ W : ℝ → ℝ, W 0 = k ∧ HasDerivAt W M 0 ∧
      (∀ᶠ p in 𝓝 (0,k), 0 < p.1 → ∃ y ∈ cappedUnitDirections, H p y = Q p) ∧
      ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∀ y ∈ cappedUnitDirections, H p y = Q p →
          (1-ε)*p.1*max 0 (p.2-W p.1) ≤ 1-y.1.2 ∧
          1-y.1.2 ≤ (1+ε)*p.1*max 0 (p.2-W p.1) := by
  intro k M H Q
  obtain ⟨W,C,hW₀,hWM,_,_,hExist,hRate⟩ := moving_cap_contact_face_rate hRoot
  refine ⟨W,hW₀,hWM,hExist.mono (fun _ h ht => ?_),?_⟩
  · obtain ⟨y,hy,hValue,_⟩ := h ht
    exact ⟨y,hy,hValue⟩
  intro ε hε
  have hNear : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,k), C*(p.1+|p.2-k|) < ε := by
    have hc : ContinuousAt (fun p : ℝ × ℝ => C*(p.1+|p.2-k|)) (0,k) := by fun_prop
    exact hc.eventually (Iio_mem_nhds (by simpa using hε.1))
  filter_upwards [hNear,hRate] with p hp hRate
  intro ht y hy hValue
  let b := max 0 (p.2-W p.1)
  have hb : 0 ≤ b := le_max_left _ _
  have h := hRate ht y hy hValue
  change |(scaledDepth p.1 y.1).2-(scaledDepth p.1 y.1).1-b| ≤ C*(p.1+|p.2-k|)*b at h
  rw [scaledDepth_gap] at h
  obtain ⟨hL,hU⟩ := abs_le.mp (h.trans (mul_le_mul_of_nonneg_right hp.le hb))
  change (1-ε)*p.1*b ≤ 1-y.1.2 ∧ 1-y.1.2 ≤ (1+ε)*p.1*b
  constructor
  · have hlo : (1-ε)*b ≤ (1-y.1.2)/p.1 := by linarith only [hL]
    simpa only [mul_right_comm] using (le_div_iff₀ ht).mp hlo
  · have hup : (1-y.1.2)/p.1 ≤ (1+ε)*b := by linarith only [hU]
    simpa only [mul_right_comm] using (div_le_iff₀ ht).mp hup

theorem tendsto_of_relative_error {f g : ℝ → ℝ} {L : Filter ℝ} {a : ℝ} (hg : Tendsto g L (𝓝 a))
    (hBounds : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ᶠ t in L,
      (1-ε)*g t ≤ f t ∧ f t ≤ (1+ε)*g t) : Tendsto f L (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let C := |a|+1
  have hC : 0 < C := by unfold C; positivity
  let ε := min (1/2 : ℝ) (δ/(2*C))
  have hε : ε ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_min (by norm_num) (div_pos hδ (by positivity)), ?_⟩
    exact (min_le_left _ _).trans_lt (by norm_num)
  have hεC : ε*C ≤ δ/2 := by
    calc
      ε*C ≤ (δ/(2*C))*C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le
      _ = δ/2 := by field_simp
  have hNear := Metric.tendsto_nhds.mp hg (min 1 (δ/2))
    (lt_min zero_lt_one (div_pos hδ (by norm_num)))
  filter_upwards [hBounds ε hε,hNear] with t hg' hNear
  rw [Real.dist_eq] at hNear ⊢
  have hMin₁ : |g t-a| < 1 := hNear.trans_le (min_le_left _ _)
  have hMinδ : |g t-a| < δ/2 := hNear.trans_le (min_le_right _ _)
  have hgC : g t ≤ C := by
    have hGa : g t-a ≤ |g t-a| := le_abs_self _
    dsimp [C]
    linarith only [hGa,hMin₁,le_abs_self a]
  have hErr : |f t-g t| ≤ ε*g t := by
    apply abs_le.mpr
    constructor <;> nlinarith only [hg'.1,hg'.2]
  calc
    |f t-a| ≤ |f t-g t|+|g t-a| := abs_sub_le _ _ _
    _ ≤ ε*C+|g t-a| :=
      add_le_add (hErr.trans (mul_le_mul_of_nonneg_left hgC hε.1.le)) le_rfl
    _ < δ := by linarith only [hεC,hMinδ]

private theorem tendsto_positive_slope_gap {U : ℝ → ℝ} {m k : ℝ} (hU0 : U 0 = k) (hU : HasDerivAt U m 0)
    {W : ℝ → ℝ} {l : ℝ} (hW : Tendsto (fun t => (W t-k)/t) (𝓝[>] 0) (𝓝 l)) :
    Tendsto (fun t => max 0 ((W t-U t)/t)) (𝓝[>] 0) (𝓝 (max 0 (l-m))) := by
  have hSlope := (hasDerivAt_iff_tendsto_slope_left_right.mp hU).2
  have hEq : slope U 0 = (fun t => (U t-k)/t) := by
    funext t
    rw [slope_def_field, sub_zero, hU0]
  rw [hEq] at hSlope
  have h := (tendsto_const_nhds (x := (0 : ℝ))).max (hW.sub hSlope)
  convert h using 1
  ext t
  rw [← sub_div]
  congr 2
  ring

set_option maxHeartbeats 1000000 in
/-- Uniform upper-depth deficit and its critical-window limit. -/
theorem moving_cap_contact_deficit :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (c, w, x, d) := input
      lineHessian (normalizeCost 1 0 w c) x d
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let M := -k^2 - (k^2*deriv (anchorScaleCoefficient rho) 1 +
      deriv (leadingGap rho) 1/k^3)/(2*radialCoefficient rho rho 1)
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (rho/(1-p.1*p.2),p.1^5,y.1,y.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ W : ℝ → ℝ, W 0 = k ∧ HasDerivAt W M 0 ∧
      (∀ᶠ p in 𝓝 (0,k), 0 < p.1 → ∃ y ∈ cappedUnitDirections, H p y = Q p) ∧
      (∀ ε ∈ Ioo (0 : ℝ) 1, ∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∀ y ∈ cappedUnitDirections, H p y = Q p →
          (1-ε)*p.1*max 0 (p.2-W p.1) ≤ 1-y.1.2 ∧
          1-y.1.2 ≤ (1+ε)*p.1*max 0 (p.2-W p.1)) ∧
      ∀ {w : ℝ → ℝ} {L : ℝ}, Tendsto (fun t => (w t-k)/t) (𝓝[>] 0) (𝓝 L) →
        ∀ {y : ℝ → (ℝ × ℝ) × (ℝ × ℝ)},
          (∀ᶠ t in 𝓝[>] 0, y t ∈ cappedUnitDirections ∧ H (t,w t) (y t) = Q (t,w t)) →
          Tendsto (fun t => (1-(y t).1.2)/t^2) (𝓝[>] 0) (𝓝 (max 0 (L-M))) := by
  intro readH rho hRoot k M H Q
  obtain ⟨W,hW0,hWM,hExist,hB⟩ := moving_cap_deficit_bound hRoot
  change W 0 = k at hW0
  change HasDerivAt W M 0 at hWM
  refine ⟨W,hW0,hWM,hExist,hB,?_⟩
  intro w L hw y hy
  have hPositive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hId : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hW : Tendsto w (𝓝[>] 0) (𝓝 k) := by
    have hz := (hw.mul hId).add tendsto_const_nhds (b := k)
    rw [mul_zero, zero_add] at hz
    apply hz.congr'
    filter_upwards [hPositive] with t ht
    rw [div_mul_cancel₀ _ ht.ne']
    ring
  have hApproach := hId.prodMk_nhds hW
  have hLb := tendsto_positive_slope_gap hW0 hWM hw
  apply tendsto_of_relative_error hLb
  intro ε hε
  filter_upwards [hApproach.eventually (hB ε hε), hPositive, hy] with t hBound ht hy
  obtain ⟨hL,hU⟩ := hBound ht (y t) hy.1 hy.2
  have hDiv (b : ℝ) : b*t*max 0 (w t-W t)/t^2 = b*max 0 ((w t-W t)/t) := by
    rw [← zero_div t, max_div_div_right ht.le, zero_div]
    field_simp
  have ht2 := pow_pos ht 2
  constructor
  · have h := (div_le_div_iff_of_pos_right ht2).2 hL
    rwa [hDiv] at h
  · have h := (div_le_div_iff_of_pos_right ht2).2 hU
    rwa [hDiv] at h

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDeficit
