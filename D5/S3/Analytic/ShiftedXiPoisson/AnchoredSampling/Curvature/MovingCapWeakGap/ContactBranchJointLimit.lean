/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchJointLimit
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchJointLimit
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Joint small-scale and small-excess limit of signed-chart branch disagreement. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDeficit

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter MeasureTheory Topology
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction WeightedCappedLimit QuarticDepthInfima
open MovingCapWeakGap ContactProfile ContactCurve ContactJointDirection ContactRegularity
open ContactSublevelVolume ContactOptimizerInvariantLaw ContactBranchDisagreementVolume
open ContactSignedDensity ContactDeficit ContactSlope
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ReflectedQuadraticSlice
open ContactBranchDisagreementCoefficient ContactBranchSmallExcess
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointLimit

noncomputable section

private theorem nominal_deficit_transfer
    {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹))
    {x : ℝ → ℝ × ℝ}
    (hX : ∀ᶠ t in 𝓝[>] (0:ℝ),
      let d := movingJointDirection rho (capAt rho (t,k)) k (t,x t)
      (depths (t,x t),d) ∈ cappedUnitDirections ∧
        contactHessian rho (t,k) (depths (t,x t),d) = contactInfimum rho (t,k)) :
    let D := radialCoefficient rho rho 1
    let M := -k^2-(k^2*deriv (anchorScaleCoefficient rho) 1+
      deriv (leadingGap rho) 1/k^3)/(2*D)
    M < 0 ∧ (∀ᶠ t in 𝓝[>] (0:ℝ), (x t).1 < (x t).2) ∧
      Tendsto (fun t => ((x t).2-(x t).1)/t) (𝓝[>] (0:ℝ)) (𝓝 (-M)) := by
  subst k
  intro D M
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
  let F := 𝓝[>] (0:ℝ)
  let y (t : ℝ) := (depths (t,x t),movingJointDirection rho (capAt rho (t,k)) k (t,x t))
  have hM : M < 0 := (moving_cap_contact_slope hRoot).1
  obtain ⟨_,_,_,_,_,hLimit⟩ := moving_cap_contact_deficit hRoot
  have hConst : Tendsto (fun t : ℝ => (k-k)/t) F (𝓝 0) := by simp [F]
  have hDef := hLimit (w := fun _ => k) hConst (y := y) hX
  change Tendsto (fun t => (1-(y t).1.2)/t^2) F (𝓝 (max 0 (0-M))) at hDef
  have hPositive : 0 < -M := neg_pos.mpr hM
  rw [zero_sub,max_eq_right hPositive.le] at hDef
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hRate : Tendsto (fun t => ((x t).2-(x t).1)/t) F (𝓝 (-M)) := by
    apply hDef.congr'
    filter_upwards [hPos] with t ht
    dsimp [y,depths]
    field_simp [ht.ne']
    ring
  refine ⟨hM,?_,hRate⟩
  filter_upwards [hPos,hRate.eventually (Ioi_mem_nhds hPositive)] with t ht h
  exact sub_pos.mp ((div_pos_iff_of_pos_right ht).mp h)

private theorem nominal_rescaled_deficit
    {x : ℝ → ℝ × ℝ} {m : ℝ}
    (hRate : Tendsto (fun t => ((x t).2-(x t).1)/t) (𝓝[>] (0:ℝ)) (𝓝 m))
    (hm : 0 < m) {s : ℝ → ℝ} :
    (∀ L : ℝ, Tendsto (fun t => t/s t) (𝓝[>] (0:ℝ)) (𝓝 L) →
      Tendsto (fun t => ((x t).2-(x t).1)/s t) (𝓝[>] (0:ℝ)) (𝓝 (m*L))) ∧
    (Tendsto (fun t => t/s t) (𝓝[>] (0:ℝ)) atTop →
      Tendsto (fun t => ((x t).2-(x t).1)/s t) (𝓝[>] (0:ℝ)) atTop) := by
  have hPos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hEq : (fun t => (t/s t)*(((x t).2-(x t).1)/t)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun t => ((x t).2-(x t).1)/s t) := by
    filter_upwards [hPos] with t ht
    rw [mul_comm, div_mul_div_comm, mul_comm t (s t), mul_div_mul_right _ _ ht.ne']
  refine ⟨fun L hL => ?_,fun hL => (hL.atTop_mul_pos hm hRate).congr' hEq⟩
  rw [mul_comm m L]
  exact (hL.mul hRate).congr' hEq

private theorem tendsto_shrinking_disagreement_slice
    {a d c s : ℝ → ℝ} {A G C : ℝ}
    (ha : Tendsto (fun t => a t/(s t)^2) (𝓝[>] (0:ℝ)) (𝓝 A))
    (hd : Tendsto d (𝓝[>] (0:ℝ)) (𝓝 G))
    (hc : Tendsto (fun t => c t/s t) (𝓝[>] (0:ℝ)) (𝓝 C))
    (hs : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0))
    (hSpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t) (hA : A ≠ 0) (hG : 0 < G) :
    Tendsto (fun t => (volume (quadraticSliceDisagreement (a t) (d t) (c t) t)).toReal/(t*s t))
      (𝓝[>] 0) (𝓝 (if 0 < A then 4*|C|/G else 0)) := by
  let F := 𝓝[>] (0:ℝ)
  let P (t : ℝ) := (d t)^2+4*t^4*(c t)^2
  let R (t : ℝ) := 1-2*a t*t^2/(√(P t)+d t)
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have htPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hdPos := hd.eventually (Ioi_mem_nhds hG)
  have ha0 : Tendsto a F (𝓝 0) := by
    have h := ha.mul (hs.pow 2)
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at h
    apply h.congr'
    filter_upwards [hSpos] with t hS
    exact div_mul_cancel₀ _ (pow_ne_zero _ hS.ne')
  have hc0 : Tendsto c F (𝓝 0) := by
    have h := hc.mul hs
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [hSpos] with t hS
    exact div_mul_cancel₀ _ hS.ne'
  have hP : Tendsto P F (𝓝 (G^2)) := by
    simpa [P] using (hd.pow 2).add
      ((tendsto_const_nhds (x := (4:ℝ))).mul (ht.pow 4) |>.mul (hc0.pow 2))
  have hsP : Tendsto (fun t => √(P t)) F (𝓝 G) := by
    change Tendsto ((fun x : ℝ => √x) ∘ P) F (𝓝 G)
    have h := (Real.continuous_sqrt.continuousAt (x := G^2)).tendsto.comp hP
    rwa [Real.sqrt_sq hG.le] at h
  have hB : Tendsto (fun t => t^2*((2*d t*a t+4*t^2*(c t)^2)/P t)) F (𝓝 (0:ℝ)) := by
    have hQ := (((tendsto_const_nhds (x := (2:ℝ))).mul hd).mul ha0).add
      (((tendsto_const_nhds (x := (4:ℝ))).mul (ht.pow 2)).mul (hc0.pow 2))
    simpa using (ht.pow 2).mul (hQ.div hP (pow_ne_zero 2 hG.ne'))
  have hR : Tendsto R F (𝓝 1) := by
    have hNum := (((tendsto_const_nhds (x := (2:ℝ))).mul ha0).mul (ht.pow 2))
    simpa [R] using (tendsto_const_nhds (x := (1:ℝ))).sub
      (hNum.div (hsP.add hd) (add_pos hG hG).ne')
  by_cases hAPos : 0 < A
  · rw [ite_eq_left hAPos]
    have hKsmall : Tendsto (fun t => (d t-t^2*a t)*(a t/(s t)^2)) F (𝓝 (G*A)) := by
      simpa using (hd.sub ((ht.pow 2).mul ha0)).mul ha
    have hRs : Tendsto (fun t => √(R t)) F (𝓝 1) := by
      change Tendsto ((fun x : ℝ => √x) ∘ R) F (𝓝 1)
      simpa using (Real.continuous_sqrt.continuousAt (x := 1)).tendsto.comp hR
    have hFormula : Tendsto (fun t => 4*|c t/s t|/√(P t)*√(R t)) F (𝓝 (4*|C|/G)) := by
      simpa using ((hc.abs.const_mul (4:ℝ)).div hsP hG.ne').mul hRs
    apply hFormula.congr'
    filter_upwards [htPos, hSpos, ha.eventually (Ioi_mem_nhds hAPos), hdPos,
      hKsmall.eventually (Ioi_mem_nhds (mul_pos hG hAPos)),
      hB.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1)),
      hR.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))]
      with t ht hS ha hd hk hB hR
    have hPos : 0 < a t := (div_pos_iff_of_pos_right (sq_pos_of_pos hS)).1 ha
    have hScaled : 0 ≤ (d t-t^2*a t)*a t := by
      have h := mul_nonneg hk.le (sq_nonneg (s t))
      rwa [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hS.ne')] at h
    have hK : 0 ≤ d t*a t+t^2*(c t)^2-t^2*(a t)^2 := by
      nlinarith only [hScaled,mul_nonneg (sq_nonneg t) (sq_nonneg (c t))]
    have h := explicit_width hPos hd ht hK hB hR.le
    rw [show (volume (quadraticSliceDisagreement (a t) (d t) (c t) t)).toReal/(t*s t) =
      ((volume (quadraticSliceDisagreement (a t) (d t) (c t) t)).toReal/t)/s t by rw [div_div]]
    rw [h, abs_div, abs_of_pos hS]
    change 4*(|c t|/s t)/√(P t)*√(R t) = (4*|c t|/√(P t)*√(R t))/s t
    ring
  · rw [ite_eq_right hAPos]
    have hAN : A < 0 := lt_of_le_of_ne (le_of_not_gt hAPos) hA
    have hMargin : Tendsto (fun t => -(t^2*(c t/s t)^2/d t)-a t/(s t)^2) F (𝓝 (-A)) := by
      simpa using ((((ht.pow 2).mul (hc.pow 2)).div hd hG.ne').neg.sub ha)
    apply tendsto_const_nhds.congr'
    filter_upwards [htPos, hSpos, hdPos, hMargin.eventually (Ioi_mem_nhds (neg_pos.mpr hAN))]
      with t ht hS hd hm
    have hScaled : a t/(s t)^2 < -(t^2*(c t/s t)^2/d t) := sub_pos.mp hm
    have hMargin : a t < -(t^2*(c t)^2/d t) := by
      have h := mul_lt_mul_of_pos_right hScaled (sq_pos_of_pos hS)
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hS.ne')] at h
      convert h using 1
      field_simp [hS.ne', hd.ne']
    have hEmpty : quadraticSliceDisagreement (a t) (d t) (c t) t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      have hBoth := both_quadratic_ge_negative_margin (b := b) hd ht.le hMargin.le
      simp only [quadraticSliceDisagreement, mem_union, Set.mem_sdiff, mem_ofPred_eq] at hb
      exact hb.elim (fun h => hBoth.1.not_gt h.1.2) (fun h => hBoth.2.not_gt h.1.2)
    simp [hEmpty]

private theorem normalized_slice_uniform_bound {a d c t s G C : ℝ}
    (ht : 0 < t) (hs : 0 < s) (hG : 0 < G) (hD : G/2 ≤ d) (hC : |c| ≤ C*s) :
    let slice := (volume : Measure ℝ) (quadraticSliceDisagreement a d c t)
    slice < ⊤ ∧ slice.toReal/(t*s) ≤ 16*C/G := by
  intro slice
  have hd : 0 < d := (half_pos hG).trans_le hD
  have hB : slice ≤ ENNReal.ofReal (8*(|c|/d)*t) :=
    (reflected_quadratic_slice_bounds (a := a) (c := c) hd ht.le).1
  have hFinite : slice < ⊤ := hB.trans_lt ENNReal.ofReal_lt_top
  have hScale : |c|/d ≤ 2*C*s/G := by
    have hC0 : 0 ≤ C*s := (abs_nonneg c).trans hC
    calc
      |c|/d ≤ (C*s)/d := div_le_div_of_nonneg_right hC hd.le
      _ ≤ (C*s)/(G/2) := div_le_div_of_nonneg_left hC0 (half_pos hG) hD
      _ = 2*C*s/G := by ring
  have hReal : slice.toReal ≤ 8*(|c|/d)*t := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  refine ⟨hFinite, (div_le_iff₀ (mul_pos ht hs)).2 ?_⟩
  calc
    slice.toReal ≤ 8*(|c|/d)*t := hReal
    _ ≤ 8*(2*C*s/G)*t := by gcongr
    _ = (16*C/G)*(t*s) := by ring

private theorem cut_boundary_null (cutoff : ℝ) :
    (volume : Measure (ℝ × ℝ)) {z | z.1-z.2 = cutoff} = 0 := by
  let boundary : Set (ℝ × ℝ) := {z | z.1-z.2 = cutoff}
  have measurableBoundary : MeasurableSet boundary :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  change (volume.prod volume) boundary = 0
  apply Measure.measure_prod_null_of_ae_null measurableBoundary
  exact Filter.Eventually.of_forall fun u => by
    have subset : Prod.mk u ⁻¹' boundary ⊆ {u-cutoff} := by
      intro v hv
      change u-v = cutoff at hv
      exact Set.mem_singleton_iff.mpr (by linarith only [hv])
    exact measure_mono_null subset (measure_singleton (u-cutoff))

private theorem ellipse_cut_height {H D : ℝ} (hH : 0 < H) (hD : 0 < D)
    {u v : ℝ} (h : H*u^2+D*v^2 < 1) :
    u-v < Real.sqrt (1/H+1/D) := by
  have hInv : 0 < 1/H+1/D := by positivity
  have hCauchy : (u-v)^2 ≤ (1/H+1/D)*(H*u^2+D*v^2) := by
    have hSquare : 0 ≤ (H*u+D*v)^2 := sq_nonneg _
    have hProd : 0 < H*D := mul_pos hH hD
    apply le_of_mul_le_mul_left _ hProd
    have hClear : H*D*((1/H+1/D)*(H*u^2+D*v^2)) -
        H*D*(u-v)^2 = (H*u+D*v)^2 := by
      field_simp [hH.ne',hD.ne']
      ring
    linarith only [hSquare,hClear]
  have hStrict := hCauchy.trans_lt (mul_lt_mul_of_pos_left h hInv)
  rw [mul_one] at hStrict
  by_cases hSign : 0 ≤ u-v
  · exact (Real.lt_sqrt hSign).2 hStrict
  · exact (lt_of_not_ge hSign).trans_le (Real.sqrt_nonneg _)

private theorem weighted_integral_cut_endpoints {H D cutoff : ℝ} (hH : 0 < H) (hD : 0 < D) :
    let integral (w : ℝ) := ∫ z : ℝ × ℝ,
      if H*z.1^2+D*z.2^2 < 1 ∧ z.1-z.2 ≤ w then |z.2| else 0
    integral 0 = 2/(3*D*Real.sqrt H) ∧
    (Real.sqrt (1/H+1/D) ≤ cutoff → integral cutoff = 4/(3*D*Real.sqrt H)) := by
  intro integral
  constructor
  · unfold integral
    convert weighted_half_ellipse_integral hH hD using 1
    apply integral_congr_ae
    filter_upwards with z
    simp only [sub_nonpos]
    simp only [and_comm]
  · intro hCut
    unfold integral
    convert (weighted_ellipse_integral hH hD).2 using 1
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : H*z.1^2+D*z.2^2 < 1
    · exact if_pos ⟨hz,(ellipse_cut_height hH hD hz).le.trans hCut⟩ |>.trans (if_pos hz).symm
    · simp [hz]

private theorem normalized_volume_eq_integral
    {E : Set ((ℝ × ℝ) × ℝ)} (hE : MeasurableSet E)
    (hFinite : ∀ᵐ z : ℝ × ℝ ∂volume, (volume : Measure ℝ) (Prod.mk z ⁻¹' E) < ⊤)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x : ℝ × ℝ) :
    (volume E).toReal/(t*s^3) = ∫ z : ℝ × ℝ,
      ((volume : Measure ℝ) (Prod.mk (s • z+x) ⁻¹' E)).toReal/(t*s) := by
  let S (z : ℝ × ℝ) := (volume : Measure ℝ) (Prod.mk z ⁻¹' E)
  let f (z : ℝ × ℝ) := (S z).toReal
  have hM : Measurable S := measurable_measure_prodMk_left hE
  have hVolume : (volume : Measure ((ℝ × ℝ) × ℝ)) E = ∫⁻ z, S z := Measure.prod_apply hE
  have hToReal := integral_toReal (μ := volume) hM.aemeasurable hFinite
  change (volume E).toReal/(t*s^3) = ∫ z, f (s • z+x)/(t*s)
  rw [integral_div, hVolume, ← hToReal]
  change (∫ z, f z)/(t*s^3) = (∫ z, f (s • z+x))/(t*s)
  have hChange := affine_depth_integral (fun z => f (z+x)) hs 0
  have hZero : ((0:ℝ),(0:ℝ)) = (0 : ℝ × ℝ) := rfl
  simp only [hZero, add_zero] at hChange
  rw [integral_add_right_eq_self (μ := volume) f x] at hChange
  rw [hChange]
  field_simp [ht.ne', hs.ne']

private theorem normalized_volume_converges
    {E : ℝ → Set ((ℝ × ℝ) × ℝ)} {x : ℝ → ℝ × ℝ} {s : ℝ → ℝ}
    {V : Set (ℝ × ℝ)} {C : ℝ} (hV : MeasurableSet V)
    (hFiniteV : (volume : Measure (ℝ × ℝ)) V ≠ ⊤)
    (hE : ∀ᶠ t in 𝓝[>] (0:ℝ), MeasurableSet (E t))
    (hS : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t)
    (hFinite : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᵐ z : ℝ × ℝ ∂volume,
      (volume : Measure ℝ) (Prod.mk z ⁻¹' E t) < ⊤) :
    let width (t : ℝ) (z : ℝ × ℝ) :=
      ((volume : Measure ℝ) (Prod.mk (s t • z+x t) ⁻¹' E t)).toReal/(t*s t)
    (∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z, ‖width t z‖ ≤ V.indicator (fun _ => C) z) →
    ∀ {density : ℝ × ℝ → ℝ},
      (∀ᵐ z ∂volume, Tendsto (fun t => width t z) (𝓝[>] (0:ℝ)) (𝓝 (density z))) →
      Tendsto (fun t => (volume (E t)).toReal/(t*(s t)^3)) (𝓝[>] (0:ℝ))
        (𝓝 (∫ z, density z)) := by
  intro width hBound density hPointwise
  have hMeas : ∀ᶠ t in 𝓝[>] (0:ℝ), AEStronglyMeasurable (width t) volume := by
    filter_upwards [hE] with t ht
    have hS : Measurable (fun z : ℝ × ℝ => (volume : Measure ℝ) (Prod.mk z ⁻¹' E t)) :=
      measurable_measure_prodMk_left ht
    have hDepth : Measurable (fun z : ℝ × ℝ => s t • z+x t) := by fun_prop
    exact ((hS.comp hDepth).ennreal_toReal.div_const (t*s t)).aestronglyMeasurable
  have hMajorant : Integrable (V.indicator (fun _ => C)) volume :=
    (integrableOn_const hFiniteV).integrable_indicator hV
  have hConvergence := tendsto_integral_filter_of_dominated_convergence
    (V.indicator (fun _ => C)) hMeas (hBound.mono fun _ hb => Eventually.of_forall hb)
    hMajorant hPointwise
  apply hConvergence.congr'
  filter_upwards [hE,hFinite,hS,self_mem_nhdsWithin (s := Ioi (0:ℝ))]
    with t he hf hs ht
  exact (normalized_volume_eq_integral he hf ht hs (x t)).symm

private theorem centered_mixed_limit
    {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0) (hRho : rho ∈ Ioo 0 1)
    (hk : 0 < k) {x : ℝ → ℝ × ℝ} (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (k,k)))
    {s : ℝ → ℝ} (hs : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0))
    (hS : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t) (w : ℝ × ℝ) :
    Tendsto (fun t => scaledRotatedMixed rho k (t,x t,s t • w+x t)/s t)
      (𝓝[>] (0:ℝ)) (𝓝 (2*radialCoefficient rho rho 1*k*w.2)) := by
  apply Metric.tendsto_nhds.2
  intro δ hδ
  let η := δ/(1+‖w‖)
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [centered_mix_error hRoot hRho hk (norm_nonneg w) hx hs hS hη] with t h
  rw [Real.dist_eq]
  refine (h w le_rfl).trans_lt ?_
  have hId : η*(1+‖w‖) = δ := by dsimp [η]; field_simp
  linarith only [hId,hη]

private theorem centered_mixed_bound
    {rho k R : ℝ} (hRoot : anchorRadialNumerator rho = 0) (hRho : rho ∈ Ioo 0 1)
    (hk : 0 < k) (hR : 0 ≤ R)
    {x : ℝ → ℝ × ℝ} (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (k,k)))
    {s : ℝ → ℝ} (hs : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0))
    (hS : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ w : ℝ × ℝ, ‖w‖ ≤ R →
      |scaledRotatedMixed rho k (t,x t,s t • w+x t)| ≤
        ((1+|2*radialCoefficient rho rho 1*k|)*R)*s t := by
  filter_upwards [hS,centered_mix_error hRoot hRho hk hR hx hs hS zero_lt_one] with t hSt hError
  intro w hw
  let m := scaledRotatedMixed rho k (t,x t,s t • w+x t)
  let B := 2*radialCoefficient rho rho 1*k
  have hV : |w.2| ≤ R := by
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hw
    exact hw.2
  have hE : |m/s t-B*w.2| ≤ R := by
    have h := hError w hw
    simpa only [one_mul] using h.trans (by simpa only [one_mul] using hw)
  have hStep : |m/s t| ≤ (1+|B|)*R := by
    calc
      |m/s t| = |(m/s t-B*w.2)+B*w.2| := by rw [sub_add_cancel]
      _ ≤ |m/s t-B*w.2|+|B*w.2| := abs_add_le _ _
      _ ≤ R+|B| * R := by
        rw [abs_mul]
        exact add_le_add hE (mul_le_mul_of_nonneg_left hV (abs_nonneg _))
      _ = _ := by ring
  rw [abs_div,abs_of_pos hSt] at hStep
  exact (div_le_iff₀ hSt).1 hStep

private theorem exact_centered_branch_slice
    {rho k t s : ℝ} {x w : ℝ × ℝ} (hRho : rho ∈ Ioo 0 1)
    (hRoot : anchorRadialNumerator rho = 0) (ht : 0 < t)
    (hCap : capAt rho (t,k) ∈ Ioo 0 1) (hDen : 0 < 1-t*k)
    (hxGeo : 0 < x.1 ∧ 0 < capSep rho (t,k,x))
    (hX : let d := movingJointDirection rho (capAt rho (t,k)) k (t,x)
      (depths (t,x),d) ∈ cappedUnitDirections ∧
        contactHessian rho (t,k) (depths (t,x),d) = contactInfimum rho (t,k))
    (hzGeom : let z := s • w+x
      0 < z.1 ∧ t*(z.1+z.2) < 1 ∧ 0 < capSep rho (t,k,z))
    (hzOrd : (s • w+x).1 ≤ (s • w+x).2) :
    let z := s • w+x
    let d := movingJointDirection rho (capAt rho (t,k)) k (t,x)
    Prod.mk z ⁻¹' branchDisagreementEvent rho k (s^2) d t =
      quadraticSliceDisagreement (s^2-normalizedReferenceExcess rho k (t,x,z))
        (rotatedSeparation rho k (t,x,z)) (scaledRotatedMixed rho k (t,x,z)) t := by
  intro z d
  have hFeas := depthTriangle_of_scaled ht hzGeom.1 hzOrd hzGeom.2.1
  have h := raw_slice_matches_quadratic (ε := s^2) hRho hRoot ht hCap hDen
    hxGeo.1 hzGeom.1 hX.1.1 hFeas hxGeo.2 hzGeom.2.2
  dsimp only at h
  rw [hX.2] at h
  exact h

private theorem centered_slices_uniformly_bounded
    {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹))
    {x : ℝ → ℝ × ℝ} (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (k,k)))
    (hX : ∀ᶠ t in 𝓝[>] (0:ℝ),
      let d := movingJointDirection rho (capAt rho (t,k)) k (t,x t)
      (depths (t,x t),d) ∈ cappedUnitDirections ∧
        contactHessian rho (t,k) (depths (t,x t),d) = contactInfimum rho (t,k))
    {s : ℝ → ℝ} (hs : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0))
    (hS : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t) :
    let E (t : ℝ) := branchDisagreementEvent rho k ((s t)^2)
      (movingJointDirection rho (capAt rho (t,k)) k (t,x t)) t
    ∃ R > 0, ∃ C ≥ 0, ∀ᶠ t in 𝓝[>] (0:ℝ), MeasurableSet (E t) ∧
      ∀ w : ℝ × ℝ,
        let slice := (volume : Measure ℝ) (Prod.mk (s t • w+x t) ⁻¹' E t)
        slice < ⊤ ∧ ‖slice.toReal/(t*s t)‖ ≤ (Metric.ball 0 R).indicator (fun _ => C) w := by
  intro E
  obtain ⟨hRho,_,_,_,hkPos,_,_⟩ := moving_stationary_branch (k := k) hRoot hk
  let F := 𝓝[>] (0:ℝ)
  let H (t : ℝ) := contactHessian rho (t,k)
  let Q (t : ℝ) := contactInfimum rho (t,k)
  let d (t : ℝ) := movingJointDirection rho (capAt rho (t,k)) k (t,x t)
  let G := jointSeparation rho (0,k,k)
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hkPos.ne'
    simpa [G,movingCap] using hG
  obtain ⟨R,hR,hSupp⟩ := nominal_scaled_depth_support hRoot hk hX hs hS
  let C₀ := (1+|2*radialCoefficient rho rho 1*k|)*R
  let C := 16*C₀/G
  have hC : 0 ≤ C := by dsimp [C,C₀]; positivity
  refine ⟨R,hR,C,hC,?_⟩
  obtain ⟨R₀,hR₀,hCentral⟩ := central_coefficient_window hRho hkPos
  obtain ⟨R₁,hR₁,hGeom⟩ := Metric.eventually_nhds_iff_ball.mp
    (nearby_scaled_depth_geometry (k := k) (q := k) hRho hkPos)
  let δ := min R₀ R₁
  have hδ : 0 < δ := lt_min hR₀ hR₁
  have hδ₀ : δ ≤ R₀ := min_le_left _ _
  have hδ₁ : δ ≤ R₁ := min_le_right _ _
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have htPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hPath := ht.prodMk_nhds (tendsto_const_nhds (x := k))
  filter_upwards [htPos,hS,hX,hSupp,hPath.eventually (capAt_admissible hRho),
    uniform_centered_depth_neighborhood hx hs hR.le hδ,
    centered_mixed_bound hRoot hRho hkPos hR.le hx hs hS] with t htt hSt hXt hSupp hCap hBall hMix
  let gate := contactSamples (H t) (d t) (Q t+(s t)^2*t^2)
  have hCC : capAt rho (t,k) ∈ Icc 0 1 := ⟨hCap.1.1.le,hCap.1.2.le⟩
  have hGate : MeasurableSet gate := contactSamples_measurable rho _ (t,k) (d t) hCC
  have hPlus := measure_branch_gate t
    (show Measurable fun b : ℝ => Real.arcsin (t*b) by fun_prop) hGate
  have hMinus := measure_branch_gate t
    (show Measurable fun b : ℝ => Real.pi-Real.arcsin (t*b) by fun_prop) hGate
  refine ⟨(hPlus.diff hMinus).union (hMinus.diff hPlus),?_⟩
  intro w
  let z := s t • w+x t
  let V := Metric.ball (0 : ℝ × ℝ) R
  change (volume : Measure ℝ) (Prod.mk z ⁻¹' E t) < ⊤ ∧
    ‖((volume : Measure ℝ) (Prod.mk z ⁻¹' E t)).toReal/(t*s t)‖ ≤ V.indicator (fun _ => C) w
  by_cases hV : w ∈ V
  · rw [indicator_of_mem hV]
    have hW : ‖w‖ ≤ R := by
      have h := Metric.mem_ball.mp hV
      simpa only [dist_zero_right] using h.le
    by_cases hOrd : z.1 ≤ z.2
    · obtain ⟨hRef,hSample⟩ := hBall w hW
      rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff,max_lt_iff] at hSample
      obtain ⟨hTime,hXBall,hZBall⟩ := hSample
      have hGeomAt (a : ℝ × ℝ) (ha : dist a (k,k) < δ) :
          0 < a.1 ∧ t*(a.1+a.2) < 1 ∧ 0 < capSep rho (t,k,a) := by
        apply hGeom (t,a)
        rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero]
        exact max_lt (hTime.trans_le hδ₁) (ha.trans_le hδ₁)
      have hXg := hGeomAt (x t) hXBall
      have hZg := hGeomAt z hZBall
      have hModel := exact_centered_branch_slice (w := w) hRho hRoot htt hCap.1 hCap.2
        ⟨hXg.1,hXg.2.2⟩ hXt hZg hOrd
      change Prod.mk z ⁻¹' E t = _ at hModel
      have hSep := (hCentral t (hTime.trans_le hδ₀) (x t) (Metric.mem_ball.mpr
        (hXBall.trans_le hδ₀)) z (Metric.mem_ball.mpr (hZBall.trans_le hδ₀))).1
      rw [hModel]
      obtain ⟨hFin,hBound⟩ := normalized_slice_uniform_bound htt hSt hG hSep.le (hMix w hW)
      refine ⟨hFin,?_⟩
      rwa [Real.norm_eq_abs,abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg (mul_nonneg htt.le hSt.le))]
    · have hEmpty : Prod.mk z ⁻¹' E t = ∅ :=
        infeasible_depth_slice_empty htt (fun h => hOrd h.2)
      simp [hEmpty,hC]
  · rw [indicator_of_notMem hV]
    have hEmpty : Prod.mk z ⁻¹' E t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      have hw := hSupp w b hb
      exact hV (Metric.mem_ball.mpr (by simpa only [dist_zero_right] using hw))
    simp [hEmpty]

private theorem centered_slice_limit_on_feasible_depth
    {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹))
    {x : ℝ → ℝ × ℝ} (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (k,k)))
    (hX : ∀ᶠ t in 𝓝[>] (0:ℝ),
      let d := movingJointDirection rho (capAt rho (t,k)) k (t,x t)
      (depths (t,x t),d) ∈ cappedUnitDirections ∧
        contactHessian rho (t,k) (depths (t,x t),d) = contactInfimum rho (t,k))
    (hInside : ∀ᶠ t in 𝓝[>] (0:ℝ), (x t).1 < (x t).2)
    {s : ℝ → ℝ} (hs : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0))
    (hS : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t)
    {w : ℝ × ℝ} (hOrd : ∀ᶠ t in 𝓝[>] (0:ℝ), (s t • w+x t).1 ≤ (s t • w+x t).2)
    (hLevel : 5*anchorScaleCoefficient rho 1*w.1^2+radialCoefficient rho rho 1*w.2^2 ≠ 1) :
    let E (t : ℝ) := branchDisagreementEvent rho k ((s t)^2)
      (movingJointDirection rho (capAt rho (t,k)) k (t,x t)) t
    let power := 5*anchorScaleCoefficient rho 1*w.1^2+radialCoefficient rho rho 1*w.2^2
    let G := jointSeparation rho (0,k,k)
    let D := radialCoefficient rho rho 1
    Tendsto (fun t => ((volume : Measure ℝ) (Prod.mk (s t • w+x t) ⁻¹' E t)).toReal/(t*s t))
      (𝓝[>] (0:ℝ)) (𝓝 (if power<1 then (8*D*k/G)*|w.2| else 0)) := by
  intro E power G D
  obtain ⟨hRho,_,_,hD,hkPos,_,_⟩ := moving_stationary_branch (k := k) hRoot hk
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hkPos.ne'
    simpa [G,movingCap] using hG
  let F := 𝓝[>] (0:ℝ)
  let z (t : ℝ) := s t • w+x t
  let a (t : ℝ) := (s t)^2-normalizedReferenceExcess rho k (t,x t,z t)
  let d (t : ℝ) := rotatedSeparation rho k (t,x t,z t)
  let c (t : ℝ) := scaledRotatedMixed rho k (t,x t,z t)
  have hEven := normalized_even_excess_at_attainer hRoot hk hx hX hInside hs hS hOrd
  have ha : Tendsto (fun t => a t/(s t)^2) F (𝓝 (1-power)) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub hEven
    apply h.congr'
    filter_upwards [hS] with t ht
    change _ - _ = a t/(s t)^2
    unfold a
    rw [sub_div,div_self (pow_ne_zero _ ht.ne')]
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have hz : Tendsto z F (𝓝 (k,k)) := by
    simpa [z] using (hs.smul (tendsto_const_nhds (x := w))).add hx
  have hPoint := ht.prodMk_nhds (hx.prodMk_nhds hz)
  obtain ⟨hCont,hAt⟩ := rotated_separation_extension (k := k) (q := k) hRho hkPos.ne' hkPos.ne'
  have hd : Tendsto d F (𝓝 G) := by
    change _ = G at hAt
    rw [← hAt]
    exact hCont.tendsto.comp hPoint
  have hc : Tendsto (fun t => c t/s t) F (𝓝 (2*D*k*w.2)) :=
    centered_mixed_limit hRoot hRho hkPos hx hs hS w
  have hMargin : 1-power ≠ 0 := sub_ne_zero.mpr hLevel.symm
  have hSlice := tendsto_shrinking_disagreement_slice ha hd hc hs hS hMargin hG
  have hEq : (if 0 < 1-power then 4*|2*D*k*w.2|/G else 0) =
    if power < 1 then (8*D*k/G)*|w.2| else 0 := by
    simp only [sub_pos]
    by_cases h : power < 1
    · simp only [if_pos h,abs_mul]
      rw [abs_of_pos (show 0 < (2:ℝ) by norm_num),abs_of_pos hD,abs_of_pos hkPos]
      ring
    · simp [h]
  rw [hEq] at hSlice
  apply hSlice.congr'
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hPath := ht.prodMk_nhds (tendsto_const_nhds (x := k))
  have hxGeo := (ht.prodMk_nhds hx).eventually
    (nearby_scaled_depth_geometry (k := k) (q := k) hRho hkPos)
  have hzGeo := (ht.prodMk_nhds hz).eventually
    (nearby_scaled_depth_geometry (k := k) (q := k) hRho hkPos)
  filter_upwards [hPos,hX,hOrd,hxGeo,hzGeo,hPath.eventually (capAt_admissible hRho)]
    with t ht hX hOrd hxg hzg hCap
  have h := exact_centered_branch_slice (w := w) hRho hRoot ht hCap.1 hCap.2
    ⟨hxg.1,hxg.2.2⟩ hX hzg hOrd
  change _ = ((volume : Measure ℝ) (Prod.mk (z t) ⁻¹' E t)).toReal/(t*s t)
  change Prod.mk (z t) ⁻¹' E t = _ at h
  rw [h]

private theorem centered_volume_for_feasible_limit
    {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹))
    {x : ℝ → ℝ × ℝ} (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (k,k)))
    (hX : ∀ᶠ t in 𝓝[>] (0:ℝ),
      let d := movingJointDirection rho (capAt rho (t,k)) k (t,x t)
      (depths (t,x t),d) ∈ cappedUnitDirections ∧
        contactHessian rho (t,k) (depths (t,x t),d) = contactInfimum rho (t,k))
    (hInside : ∀ᶠ t in 𝓝[>] (0:ℝ), (x t).1 < (x t).2)
    {s : ℝ → ℝ} (hs : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0))
    (hS : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t) {V : Set (ℝ × ℝ)} [DecidablePred (· ∈ V)]
    (hRegion : ∀ᵐ w : ℝ × ℝ ∂volume,
      ∀ᶠ t in 𝓝[>] (0:ℝ), (s t • w+x t).1 ≤ (s t • w+x t).2 ↔ w ∈ V) :
    let E (t : ℝ) := branchDisagreementEvent rho k ((s t)^2)
      (movingJointDirection rho (capAt rho (t,k)) k (t,x t)) t
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let G := jointSeparation rho (0,k,k)
    Tendsto (fun t => (volume (E t)).toReal/(t*(s t)^3)) (𝓝[>] (0:ℝ))
      (𝓝 ((8*D*k/G)*∫ w : ℝ × ℝ, if w ∈ V ∧ 5*A*w.1^2+D*w.2^2<1 then |w.2| else 0)) := by
  intro E A D G
  let F := 𝓝[>] (0:ℝ)
  let p (w : ℝ × ℝ) := 5*A*w.1^2+D*w.2^2
  let C₀ := 8*D*k/G
  let f (w : ℝ × ℝ) := if w ∈ V ∧ p w<1 then |w.2| else 0
  obtain ⟨_,_,_,hD,_,_,_⟩ := moving_stationary_branch (k := k) hRoot hk
  obtain ⟨R,hR,C,hC,hBound⟩ := centered_slices_uniformly_bounded hRoot hk hx hX hs hS
  change ∀ᶠ t in F, MeasurableSet (E t) ∧ ∀ w : ℝ × ℝ,
    (volume : Measure ℝ) (Prod.mk (s t • w+x t) ⁻¹' E t) < ⊤ ∧
    ‖((volume : Measure ℝ) (Prod.mk (s t • w+x t) ⁻¹' E t)).toReal/(t*s t)‖ ≤
      (Metric.ball (0 : ℝ × ℝ) R).indicator (fun _ => C) w at hBound
  have hMeas : ∀ᶠ t in F, MeasurableSet (E t) := hBound.mono fun _ h => h.1
  have hFinite : ∀ᶠ t in F, ∀ᵐ z : ℝ × ℝ ∂volume,
      (volume : Measure ℝ) (Prod.mk z ⁻¹' E t) < ⊤ := by
    filter_upwards [hBound,hS] with t hBound hS
    exact Eventually.of_forall fun z => by
      let w := (s t)⁻¹ • (z-x t)
      have h := (hBound.2 w).1
      have hEq : s t • w+x t = z := by
        dsimp only [w]
        rw [smul_smul,mul_inv_cancel₀ hS.ne',one_smul,sub_add_cancel]
      rwa [hEq] at h
  rw [← integral_const_mul]
  apply normalized_volume_converges Metric.isOpen_ball.measurableSet measure_ball_ne_top hMeas hS
    hFinite (hBound.mono fun _ h w => (h.2 w).2)
  have hLevels : ∀ᵐ w : ℝ × ℝ ∂volume, p w ≠ 1 := by
    rw [ae_iff]
    simpa only [ne_eq,not_not] using ellipse_boundary_null (H := 5*A) hD
  filter_upwards [hRegion,hLevels] with w hOrder hLevel
  by_cases hV : w ∈ V
  · have hFeas := hOrder.mono fun _ hw => hw.mpr hV
    have h := centered_slice_limit_on_feasible_depth hRoot hk hx hX hInside hs hS hFeas hLevel
    have hDensity : (if p w<1 then C₀*|w.2| else 0) = C₀*f w := by
      by_cases hp : p w<1 <;> simp [f,hV,hp]
    change Tendsto (fun t => ((volume : Measure ℝ) (Prod.mk (s t • w+x t) ⁻¹' E t)).toReal/(t*s t))
      F (𝓝 (if p w<1 then C₀*|w.2| else 0)) at h
    rwa [hDensity] at h
  · have hDensity : C₀*f w = 0 := by simp [f,hV]
    rw [hDensity]
    apply tendsto_const_nhds.congr'
    have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
    filter_upwards [hPos,hOrder] with t ht hOrder
    have hInfeasible : ¬ (s t • w+x t).1 ≤ (s t • w+x t).2 := fun h => hV (hOrder.mp h)
    have hEmpty : Prod.mk (s t • w+x t) ⁻¹' E t = ∅ :=
      infeasible_depth_slice_empty ht (fun h => hInfeasible h.2)
    simp [hEmpty]

private theorem centered_depth_order {x w : ℝ × ℝ} {s : ℝ} (hs : 0 < s) :
    (s • w+x).1 ≤ (s • w+x).2 ↔ w.1-w.2 ≤ (x.2-x.1)/s := by
  change s*w.1+x.1 ≤ s*w.2+x.2 ↔ _
  rw [le_div_iff₀ hs]
  constructor <;> intro h <;> nlinarith only [h]

private theorem centered_order_finite
    {x : ℝ → ℝ × ℝ} {s : ℝ → ℝ} {cut : ℝ}
    (hS : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t)
    (hCut : Tendsto (fun t => ((x t).2-(x t).1)/s t) (𝓝[>] (0:ℝ)) (𝓝 cut)) :
    ∀ᵐ w : ℝ × ℝ ∂volume,
      ∀ᶠ t in 𝓝[>] (0:ℝ), (s t • w+x t).1 ≤ (s t • w+x t).2 ↔ w.1-w.2 ≤ cut := by
  have hAE : ∀ᵐ w : ℝ × ℝ ∂volume, w.1-w.2 ≠ cut := by
    rw [ae_iff]
    simpa only [ne_eq,not_not] using cut_boundary_null cut
  filter_upwards [hAE] with w hw
  rcases lt_or_gt_of_ne hw with h | h
  · filter_upwards [hS,hCut.eventually (Ioi_mem_nhds h)] with t ht hNear
    rw [centered_depth_order ht]
    exact iff_of_true hNear.le h.le
  · filter_upwards [hS,hCut.eventually (Iio_mem_nhds h)] with t ht hNear
    rw [centered_depth_order ht]
    exact iff_of_false hNear.not_ge h.not_ge

private theorem centered_order_unbounded
    {x : ℝ → ℝ × ℝ} {s : ℝ → ℝ}
    (hS : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t)
    (hCut : Tendsto (fun t => ((x t).2-(x t).1)/s t) (𝓝[>] (0:ℝ)) atTop) :
    ∀ᵐ w : ℝ × ℝ ∂volume,
      ∀ᶠ t in 𝓝[>] (0:ℝ), (s t • w+x t).1 ≤ (s t • w+x t).2 ↔ w ∈ (univ : Set (ℝ × ℝ)) := by
  exact Eventually.of_forall fun w => by
    filter_upwards [hS,hCut.eventually_ge_atTop (w.1-w.2)] with t ht hNear
    rw [centered_depth_order ht]
    exact iff_of_true hNear (mem_univ _)

/-- The signed-chart volume has a rate-dependent weighted ellipse limit at nominal contact. -/
theorem nominal_joint_branch_limit
    {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) :
    let A := anchorScaleCoefficient rho 1
    let B := leadingGap rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*B/(2*A))^((5:ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    let M := -k^2-(k^2*deriv (anchorScaleCoefficient rho) 1+
      deriv (leadingGap rho) 1/k^3)/(2*D)
    let F := 𝓝[>] (0:ℝ)
    let H (t : ℝ) := contactHessian rho (t,k)
    let Q (t : ℝ) := contactInfimum rho (t,k)
    ∀ {s : ℝ → ℝ}, Tendsto s F (𝓝 0) → (∀ᶠ t in F, 0 < s t) →
    ∀ {y : ℝ → (ℝ × ℝ) × (ℝ × ℝ)},
    (∀ᶠ t in F, y t ∈ cappedUnitDirections ∧ H t (y t) = Q t) →
    let V (t : ℝ) := (volume (branchDisagreementEvent rho k ((s t)^2) (y t).2 t)).toReal/(t*(s t)^3)
    let mass (cut : ℝ) := ∫ w : ℝ × ℝ,
      if w.1-w.2 ≤ cut ∧ 5*A*w.1^2+D*w.2^2<1 then |w.2| else 0
    (∀ L : ℝ, Tendsto (fun t => t/s t) F (𝓝 L) →
      Tendsto V F (𝓝 (8*D*k/G*mass ((-M)*L)))) ∧
    (Tendsto (fun t => t/s t) F atTop → Tendsto V F (𝓝 (32*k/(3*G*Real.sqrt (5*A))))) ∧
    (8*D*k/G*mass 0 = 16*k/(3*G*Real.sqrt (5*A))) ∧
    (∀ cut ≥ Real.sqrt (1/(5*A)+1/D),
      8*D*k/G*mass cut = 32*k/(3*G*Real.sqrt (5*A))) := by
  intro A B D k G M F H Q s hs hS y hy V mass
  obtain ⟨hRho,hA,_,hD,hk,_,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hG
  obtain ⟨x,hx,hX⟩ := chosen_contact_reference (k := k) hRoot rfl
  obtain ⟨hM,hInside,hRate⟩ := nominal_deficit_transfer (k := k) hRoot rfl hX
  obtain ⟨hFiniteCut,hInfiniteCut⟩ := nominal_rescaled_deficit (s := s) hRate (neg_pos.mpr hM)
  change ∀ L : ℝ, Tendsto (fun t => t/s t) F (𝓝 L) →
    Tendsto (fun t => ((x t).2-(x t).1)/s t) F (𝓝 ((-M)*L)) at hFiniteCut
  let d (t : ℝ) := movingJointDirection rho (capAt rho (t,k)) k (t,x t)
  let U (t : ℝ) := (volume (branchDisagreementEvent rho k ((s t)^2) (d t) t)).toReal/(t*(s t)^3)
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hPath := ht.prodMk_nhds (tendsto_const_nhds (x := k))
  have hV : U =ᶠ[F] V := by
    filter_upwards [hPos,hX,hy,hPath.eventually (moving_cap_contact_observation_independent hRoot)]
      with t ht hx hy hInv
    obtain ⟨_,hAxis,_⟩ := hInv ht (depths (t,x t),d t) hx.1 hx.2 (y t) hy.1 hy.2
    have hEvent : branchDisagreementEvent rho k ((s t)^2) (d t) t =
        branchDisagreementEvent rho k ((s t)^2) (y t).2 t := by
      rcases hAxis with h | h
      · rw [h]
      · rw [h]
        have hGate := contactSamples_neg (normalizeCost 1 0 (t^5) (capAt rho (t,k)))
          (d t) (Q t+(s t)^2*t^2)
        change contactSamples (H t) (-d t) (Q t+(s t)^2*t^2) =
          contactSamples (H t) (d t) (Q t+(s t)^2*t^2) at hGate
        unfold branchDisagreementEvent
        dsimp only
        change _ = _
        rw [hGate]
    dsimp only [U,V]
    rw [hEvent]
  change 0 < D at hD
  have hFactorHalf : 8*D*k/G*(2/(3*D*Real.sqrt (5*A))) = 16*k/(3*G*Real.sqrt (5*A)) := by
    field_simp [hG.ne',hD.ne', (Real.sqrt_pos.2 (by positivity : 0 < 5*A)).ne']
    ring
  have hFactorFull : 8*D*k/G*(4/(3*D*Real.sqrt (5*A))) = 32*k/(3*G*Real.sqrt (5*A)) := by
    field_simp [hG.ne',hD.ne', (Real.sqrt_pos.2 (by positivity : 0 < 5*A)).ne']
    ring
  refine ⟨?_,?_,?_,?_⟩
  · intro L hL
    have hRegion := centered_order_finite hS (hFiniteCut L hL)
    have h := centered_volume_for_feasible_limit (V := {w : ℝ × ℝ | w.1-w.2 ≤ (-M)*L}) hRoot rfl hx hX hInside hs hS hRegion
    exact h.congr' hV
  · intro hL
    have hRegion := centered_order_unbounded hS (hInfiniteCut hL)
    have h := centered_volume_for_feasible_limit hRoot rfl hx hX hInside hs hS hRegion
    have hInt : (∫ w : ℝ × ℝ, if w ∈ (univ : Set (ℝ × ℝ)) ∧
        5*A*w.1^2+D*w.2^2<1 then |w.2| else 0) = 4/(3*D*Real.sqrt (5*A)) := by
      simpa only [mem_univ,true_and] using (weighted_ellipse_integral (H := 5*A) (by positivity) hD).2
    change Tendsto U F (𝓝 (8*D*k/G * (∫ w : ℝ × ℝ, if w ∈ (univ : Set (ℝ × ℝ)) ∧
      5*A*w.1^2+D*w.2^2<1 then |w.2| else 0))) at h
    rw [hInt,hFactorFull] at h
    exact h.congr' hV
  · rw [← hFactorHalf]
    congr 1
    simpa only [and_comm] using (weighted_integral_cut_endpoints (H := 5*A) (cutoff := 0) (by positivity) hD).1
  · intro cut hCut
    rw [← hFactorFull]
    congr 1
    simpa only [and_comm] using (weighted_integral_cut_endpoints (H := 5*A) (cutoff := cut) (by positivity) hD).2 hCut

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointLimit
