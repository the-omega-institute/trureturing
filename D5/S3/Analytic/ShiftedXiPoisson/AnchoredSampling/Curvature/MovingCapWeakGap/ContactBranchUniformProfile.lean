/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchUniformProfile
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchUniformProfile
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform signed disagreement profile across the moving contact threshold. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveLimit
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchInactiveLimit
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter MeasureTheory Topology
open scoped Topology Classical
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction WeightedCappedLimit QuarticDepthInfima
open MovingCapWeakGap ContactProfile ContactCurve ContactJointDirection ContactRegularity
open ContactSublevelVolume ContactOptimizerInvariantLaw ContactBranchDisagreementVolume
open ContactSignedDensity ContactDeficit ContactSlope
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ReflectedQuadraticSlice
open ContactBranchSmallExcess ContactBranchJointLimit ContactBranchActiveLimit ContactBranchFiniteLimit
open ContactBranchInactiveLimit ContactBranchDisagreementCoefficient



namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
namespace ContactBranchUniformProfile

noncomputable section


private def contactProfileIntegral (H D a L : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, if p.1-p.2 ≤ max 0 L ∧
    H*p.1^2+D*p.2^2+2*a*max 0 (-L)*(p.2-p.1)<1 then |p.2| else 0

private theorem continuous_contact_profile {H D a : ℝ}
    (hH : 0 < H) (hD : 0 < D) (ha : 0 ≤ a) :
    Continuous (contactProfileIntegral H D a) := by
  apply continuous_iff_continuousAt.mpr
  intro L
  let energy (l : ℝ) (p : ℝ × ℝ) :=
    H*p.1^2+D*p.2^2+2*a*max 0 (-l)*(p.2-p.1)
  let f (l : ℝ) (p : ℝ × ℝ) :=
    if p.1-p.2 ≤ max 0 l ∧ (energy l p)<1 then |p.2| else 0
  let R := √(1/H)
  let S := √(1/D)
  let box := Icc (-R) R ×ˢ Icc (-S) S
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hBox : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
  have hBoxFin : (volume : Measure (ℝ × ℝ)) box ≠ ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hMajorant : Integrable (box.indicator (fun _ => S)) (volume : Measure (ℝ × ℝ)) :=
    (integrableOn_const hBoxFin).integrable_indicator hBox
  have hMeas : ∀ᶠ l in 𝓝 L, AEStronglyMeasurable (f l) volume := by
    refine Eventually.of_forall fun l => Measurable.aestronglyMeasurable ?_
    have hOrder : Measurable (fun p : ℝ × ℝ => p.1-p.2) := by fun_prop
    have hEnergy : Measurable (energy l) := by unfold energy; fun_prop
    exact Measurable.ite ((measurableSet_le hOrder measurable_const).inter
      (measurableSet_lt hEnergy measurable_const)) (by fun_prop) measurable_const
  have hBound : ∀ᶠ l in 𝓝 L, ∀ᵐ p ∂volume, ‖f l p‖ ≤ box.indicator (fun _ => S) p := by
    exact Eventually.of_forall fun l => Eventually.of_forall fun p => by
      by_cases hp : p.1-p.2 ≤ max 0 l ∧ energy l p<1
      · have hLinear : 0 ≤ 2*a*max 0 (-l)*(p.2-p.1) := by
          rcases le_or_gt 0 l with hl | hl
          · rw [max_eq_left (neg_nonpos.mpr hl),mul_zero,zero_mul]
          · have hOrd := hp.1
            rw [max_eq_left hl.le] at hOrd
            exact mul_nonneg (by positivity) (sub_nonneg.mpr (sub_nonpos.mp hOrd))
        have hEnergy := hp.2
        dsimp only [energy] at hEnergy
        have hFirst : H*p.1^2 ≤ 1 := by
          nlinarith only [hEnergy,hLinear,mul_nonneg hD.le (sq_nonneg p.2)]
        have hSecond : D*p.2^2 ≤ 1 := by
          nlinarith only [hEnergy,hLinear,mul_nonneg hH.le (sq_nonneg p.1)]
        have hU : |p.1| ≤ R := by
          apply (Real.le_sqrt (abs_nonneg _) (by positivity)).2
          rw [sq_abs]
          exact (le_div_iff₀ hH).2 (by linarith only [hFirst])
        have hV : |p.2| ≤ S := by
          apply (Real.le_sqrt (abs_nonneg _) (by positivity)).2
          rw [sq_abs]
          exact (le_div_iff₀ hD).2 (by linarith only [hSecond])
        have hMem : p ∈ box := ⟨abs_le.mp hU,abs_le.mp hV⟩
        rw [indicator_of_mem hMem,show f l p = |p.2| from ite_eq_left hp,Real.norm_eq_abs,abs_abs]
        exact hV
      · rw [show f l p = 0 from ite_eq_right hp,norm_zero]
        exact indicator_nonneg (fun _ _ => hS) p
  have hPoint : ∀ᵐ p ∂volume, Tendsto (fun l => f l p) (𝓝 L) (𝓝 (f L p)) := by
    have hCutNull : ∀ᵐ p : ℝ × ℝ ∂volume, p.1-p.2 ≠ max 0 L := by
      rw [ae_iff]
      simpa only [ne_eq,not_not] using cut_boundary_null (max 0 L)
    have hEnergyNull : ∀ᵐ p : ℝ × ℝ ∂volume, energy L p ≠ 1 := by
      rw [ae_iff]
      simpa only [ne_eq,not_not,energy] using
        tilted_energy_level_null (H := H) (m := 2*a*max 0 (-L)) hD.ne'
    filter_upwards [hCutNull,hEnergyNull] with p hCut hLev
    have hL : Tendsto (fun l : ℝ => max 0 l) (𝓝 L) (𝓝 (max 0 L)) :=
      ((continuous_const : Continuous (fun _ : ℝ => (0:ℝ))).max continuous_id).continuousAt
    have hE : Tendsto (fun l => energy l p) (𝓝 L) (𝓝 (energy L p)) := by
      apply ContinuousAt.tendsto
      unfold energy
      fun_prop
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hCut with hCut | hCut
    · rcases lt_or_gt_of_ne hLev with hLev | hLev
      · filter_upwards [hL.eventually (Ioi_mem_nhds hCut),hE.eventually (Iio_mem_nhds hLev)]
          with l hcl hel
        rw [show f L p = |p.2| from ite_eq_left ⟨hCut.le,hLev⟩,
          show f l p = |p.2| from ite_eq_left ⟨hcl.le,hel⟩]
      · filter_upwards [hE.eventually (Ioi_mem_nhds hLev)] with l hel
        rw [show f L p = 0 from ite_eq_right (fun h => hLev.not_gt h.2),
          show f l p = 0 from ite_eq_right (fun h => hel.not_gt h.2)]
    · filter_upwards [hL.eventually (Iio_mem_nhds hCut)] with l hcl
      rw [show f L p = 0 from ite_eq_right (fun h => hCut.not_ge h.1),
        show f l p = 0 from ite_eq_right (fun h => hcl.not_ge h.1)]
  exact tendsto_integral_filter_of_dominated_convergence
    (box.indicator (fun _ => S)) hMeas hBound hMajorant hPoint


private theorem weighted_profile_change_of_variables {H D a l : ℝ} (hl : 0 < l) :
    l * (∫ p : ℝ × ℝ, if p.1 ≤ p.2 ∧ H*p.1^2+D*p.2^2+2*a*l*(p.2-p.1)<1
      then |p.2| else 0) =
    ∫ q : ℝ × ℝ, if 0 ≤ q.2 ∧ H*q.1^2+D*(q.1+q.2/l)^2+2*a*q.2<1
        then |q.1+q.2/l| else 0 := by
  let f (p : ℝ × ℝ) :=
    if p.1 ≤ p.2 ∧ H*p.1^2+D*p.2^2+2*a*l*(p.2-p.1)<1 then |p.2| else 0
  let chart := activeDepthChart (0 : ℝ × ℝ) 1 l
  have hF : Measurable f := by
    have e : Measurable (fun p : ℝ × ℝ => H*p.1^2+D*p.2^2+2*a*l*(p.2-p.1)) := by fun_prop
    exact Measurable.ite ((measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_lt e measurable_const)) (by fun_prop) measurable_const
  have hChart : Measurable chart := by unfold chart activeDepthChart; fun_prop
  have h := integral_map_of_stronglyMeasurable (μ := (volume : Measure (ℝ × ℝ))) hChart hF.stronglyMeasurable
  change (∫ p, f p ∂(volume : Measure (ℝ × ℝ)).map chart) = ∫ q, f (chart q) at h
  rw [active_chart_map zero_lt_one hl,integral_smul_measure] at h
  simp only [one_pow,div_one,ENNReal.toReal_ofReal hl.le,smul_eq_mul] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  have hZ : (chart q).2 = q.1+q.2/l := by
    dsimp [chart,activeDepthChart]
    simp only [zero_add,one_mul,one_pow,one_div]
    rw [inv_mul_eq_div]
  have hU : (chart q).1 = q.1 := by simp [chart,activeDepthChart]
  have hOrder : (chart q).1 ≤ (chart q).2 ↔ 0 ≤ q.2 := by
    rw [hU,hZ,le_add_iff_nonneg_right]
    simpa only [zero_mul] using (le_div_iff₀ hl (a := 0) (b := q.2))
  have hLinear : 2*a*l*(q.1+q.2/l-q.1) = 2*a*q.2 := by
    field_simp [hl.ne']
    ring
  dsimp only [f]
  simp only [hU,hZ] at hOrder
  simp only [hU,hZ,hOrder,hLinear]

private theorem weighted_active_profile_endpoint {H D a : ℝ} (hH : 0 < H) (hD : 0 < D) (ha : 0 < a) :
    Tendsto (fun l : ℝ => l * (∫ p : ℝ × ℝ, if p.1 ≤ p.2 ∧ H*p.1^2+D*p.2^2+2*a*l*(p.2-p.1)<1
      then |p.2| else 0)) atTop (𝓝 (1/(4*a*(H+D)))) := by
  let f (l : ℝ) (q : ℝ × ℝ) :=
    if 0 ≤ q.2 ∧ H*q.1^2+D*(q.1+q.2/l)^2+2*a*q.2<1 then |q.1+q.2/l| else 0
  let g (q : ℝ × ℝ) := if 0 ≤ q.2 ∧ (H+D)*q.1^2+2*a*q.2<1 then |q.1| else 0
  let R := √(1/H)
  let B := 1/(2*a)
  let box := Icc (-R) R ×ˢ Icc (0:ℝ) B
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hB : 0 < B := by dsimp [B]; positivity
  have hBox : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
  have hBoxFin : (volume : Measure (ℝ × ℝ)) box ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hMajorant : Integrable (box.indicator (fun _ => R+B)) (volume : Measure (ℝ × ℝ)) :=
    (integrableOn_const hBoxFin).integrable_indicator hBox
  have hMeas : ∀ᶠ l : ℝ in atTop, AEStronglyMeasurable (f l) volume := by
    refine Eventually.of_forall fun l => Measurable.aestronglyMeasurable ?_
    have e : Measurable (fun p : ℝ × ℝ => H*p.1^2+D*(p.1+p.2/l)^2+2*a*p.2) := by fun_prop
    exact Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt e measurable_const)) (by fun_prop) measurable_const
  have hDom : ∀ᶠ l : ℝ in atTop, ∀ᵐ q : ℝ × ℝ ∂volume, ‖f l q‖ ≤ box.indicator (fun _ => R+B) q := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with l hl
    exact Eventually.of_forall fun q => by
      by_cases h : 0 ≤ q.2 ∧ H*q.1^2+D*(q.1+q.2/l)^2+2*a*q.2<1
      · have hL : 0 < l := zero_lt_one.trans_le hl
        have hLinear : 0 ≤ 2*a*q.2 := mul_nonneg (by positivity) h.1
        have hFirst : H*q.1^2 ≤ 1 := by
          nlinarith only [h.2,hLinear,mul_nonneg hD.le (sq_nonneg (q.1+q.2/l))]
        have hSecond : (2*a)*q.2 ≤ 1 := by
          nlinarith only [h.2,mul_nonneg hH.le (sq_nonneg q.1),mul_nonneg hD.le (sq_nonneg (q.1+q.2/l))]
        have hU : |q.1| ≤ R := by
          apply (Real.le_sqrt (abs_nonneg _) (by positivity)).2
          rw [sq_abs]
          exact (le_div_iff₀ hH).2 (by linarith only [hFirst])
        have hV : q.2 ≤ B := (le_div_iff₀ (by positivity : 0 < 2*a)).2 (by linarith only [hSecond])
        have hMem : q ∈ box := ⟨abs_le.mp hU,⟨h.1,hV⟩⟩
        rw [indicator_of_mem hMem]
        rw [show f l q = |q.1+q.2/l| from ite_eq_left h,Real.norm_eq_abs,abs_abs]
        exact (abs_add_le _ _).trans (add_le_add hU (by
          rw [abs_of_nonneg (div_nonneg h.1 hL.le)]
          exact (div_le_self h.1 hl).trans hV))
      · simp only [f,h,ite_false,norm_zero]
        exact indicator_nonneg (fun _ _ => add_nonneg hR hB.le) q
  have hPoint : ∀ᵐ q ∂volume, Tendsto (fun l => f l q) atTop (𝓝 (g q)) := by
    have hAE : ∀ᵐ q : ℝ × ℝ ∂volume, (H+D)*q.1^2+2*a*q.2 ≠ 1 := by
      rw [ae_iff]
      simpa only [ne_eq,not_not] using active_energy_level_null (H := H) (D := D) ha
    filter_upwards [hAE] with q hq
    have hX : Tendsto (fun l : ℝ => q.1+q.2/l) atTop (𝓝 q.1) := by
      have h := (tendsto_const_nhds (x := q.1)).add (tendsto_inv_atTop_zero.const_mul q.2)
      simpa only [div_eq_mul_inv,mul_zero,add_zero] using h
    have hE : Tendsto (fun l : ℝ => H*q.1^2+D*(q.1+q.2/l)^2+2*a*q.2) atTop
        (𝓝 ((H+D)*q.1^2+2*a*q.2)) := by
      simpa only [add_mul] using (((tendsto_const_nhds (x := H*q.1^2)).add
        ((hX.pow 2).const_mul D)).add_const (2*a*q.2))
    by_cases hZ : 0 ≤ q.2
    · rcases lt_or_gt_of_ne hq with hIn | hOut
      · simp only [g,hZ,true_and,hIn,ite_true]
        apply hX.abs.congr'
        filter_upwards [hE.eventually (Iio_mem_nhds hIn)] with l h
        simp only [f,hZ,h,and_self,ite_true]
      · simp only [g,hZ,true_and,hOut.not_gt,ite_false]
        apply tendsto_const_nhds.congr'
        filter_upwards [hE.eventually (Ioi_mem_nhds hOut)] with l h
        simp only [f,hZ,h.not_gt,true_and,ite_false]
    · have hf (l : ℝ) : f l q = 0 := by simp only [f,hZ,false_and,ite_false]
      simpa only [hf,g,hZ,false_and,ite_false] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) atTop (𝓝 0))
  have hInt := tendsto_integral_filter_of_dominated_convergence
    (box.indicator (fun _ => R+B)) hMeas hDom hMajorant hPoint
  have hMass : (∫ q, g q) = 1/(4*a*(H+D)) := active_weighted_area (add_pos hH hD) ha
  rw [hMass] at hInt
  apply hInt.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  exact (weighted_profile_change_of_variables (H := H) (D := D) (a := a) hl).symm


private def extendScale {A : Type*} (u : ℕ → ℝ) (x : ℕ → A) (f : ℝ → A) (t : ℝ) : A :=
  if t ∈ range u then x (Function.invFun u t) else f t

private theorem extendScale_at {A : Type*} {u : ℕ → ℝ} (hu : Function.Injective u)
    (x : ℕ → A) (f : ℝ → A) (n : ℕ) : extendScale u x f (u n) = x n := by
  rw [extendScale, ite_eq_left (mem_range_self n), Function.leftInverse_invFun hu n]

private theorem eventually_extendScale {A : Type*} {u : ℕ → ℝ} {x : ℕ → A} {f : ℝ → A}
    {P : ℝ → A → Prop} (hu : Function.Injective u) (hPos : ∀ n, 0 < u n)
    (hSeq : ∀ᶠ n in atTop, P (u n) (x n))
    (hDefault : ∀ᶠ t in 𝓝[>] (0 : ℝ), P t (f t)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), P t (extendScale u x f t) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hSeq
  have hExclude : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ n ∈ Iio N, t ≠ u n :=
    (finite_lt_nat N).eventually_all.2 fun n _ =>
      eventually_ne_nhdsWithin (hPos n).ne
  filter_upwards [hExclude,hDefault] with t hExclude hDefault
  by_cases ht : t ∈ range u
  · obtain ⟨n, rfl⟩ := ht
    rw [extendScale_at hu]
    exact hN n (le_of_not_gt fun hn => hExclude n hn rfl)
  · simpa only [extendScale,ite_eq_right ht] using hDefault

private def defaultOffset (L : EReal) (t : ℝ) : ℝ :=
  EReal.rec (-t) (fun l : ℝ => l * t^2) t L

private theorem defaultRate (L : EReal) :
    Tendsto (fun t : ℝ => ((defaultOffset L t / t^2 : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  induction L using EReal.rec with
  | bot =>
    apply EReal.tendsto_coe_nhds_bot_iff.mpr
    apply (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero).congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    simp only [Function.comp_apply,defaultOffset,EReal.rec_bot]
    have htn : t ≠ 0 := (mem_Ioi.mp ht).ne'
    field_simp [htn]
  | top =>
    apply EReal.tendsto_coe_nhds_top_iff.mpr
    apply tendsto_inv_nhdsGT_zero.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    simp only [defaultOffset,EReal.rec_top]
    have htn : t ≠ 0 := (mem_Ioi.mp ht).ne'
    field_simp [htn]
  | coe L =>
    apply EReal.tendsto_coe.mpr
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    simp only [defaultOffset,EReal.rec_coe]
    have htn : t ≠ 0 := (mem_Ioi.mp ht).ne'
    field_simp [htn]

private theorem defaultOffset_tendsto (L : EReal) :
    Tendsto (defaultOffset L) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  induction L using EReal.rec with
  | bot => change Tendsto (fun t : ℝ => -t) _ _; simpa only [neg_zero] using ht.neg
  | top => exact ht
  | coe L =>
      change Tendsto (fun t : ℝ => L*t^2) _ _
      simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero] using (ht.pow 2).const_mul L

private def Attains (rho : ℝ) (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) : Prop :=
  y ∈ cappedUnitDirections ∧ contactHessian rho p y = contactInfimum rho p

private def IsContactCurve (rho k : ℝ) (W : ℝ → ℝ) : Prop :=
  ∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
    ∃ y ∈ cappedUnitDirections, contactHessian rho p y = contactInfimum rho p ∧
      ∀ z ∈ cappedUnitDirections, contactHessian rho p z = contactInfimum rho p →
        z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)

/-- The optimizer boundary determines the contact curve on the positive side of the origin. -/
private theorem contactCurve_eventuallyEq {rho k : ℝ} {W V : ℝ → ℝ}
    (hW : Tendsto W (𝓝[>] (0:ℝ)) (𝓝 k)) (hV : Tendsto V (𝓝[>] (0:ℝ)) (𝓝 k))
    (hCW : IsContactCurve rho k W) (hCV : IsContactCurve rho k V) :
    W =ᶠ[𝓝[>] (0:ℝ)] V := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  unfold IsContactCurve at hCW hCV
  have hp {A B : ℝ → ℝ} (hA : Tendsto A (𝓝[>] 0) (𝓝 k))
      (hCA : IsContactCurve rho k A) (hCB : IsContactCurve rho k B) :
      ∀ᶠ t in 𝓝[>] 0, A t ≤ B t := by
    unfold IsContactCurve at hCA hCB
    have hPair := ht.prodMk_nhds hA
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      hPair.eventually hCA, hPair.eventually hCB] with t ht hA hB
    obtain ⟨y, hy, hyt, hYA⟩ := hA ht
    obtain ⟨_, _, _, hYB⟩ := hB ht
    exact (hYB y hy hyt).2.mp ((hYA y hy hyt).2.mpr le_rfl)
  filter_upwards [hp hW hCW hCV, hp hV hCV hCW] with t h₁ h₂
  exact le_antisymm h₁ h₂

/-- Fill unsampled scales with a path having the same compactified rate limit. -/
private theorem extend_contact_path {rho k : ℝ} {W : ℝ → ℝ}
    (hW : Tendsto W (𝓝[>] (0:ℝ)) (𝓝 k)) (hC : IsContactCurve rho k W)
    {t s w : ℕ → ℝ} {y : ℕ → (ℝ × ℝ) × (ℝ × ℝ)} {L : EReal}
    (ht : Function.Injective t) (htPos : ∀ n, 0 < t n)
    (hs : Tendsto s atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 k))
    (hsPos : ∀ n, 0 < s n) (hy : ∀ n, Attains rho (t n,w n) (y n))
    (hRate : Tendsto (fun n => (((w n-W (t n))/s n : ℝ) : EReal)) atTop (𝓝 L)) :
    ∃ S Wp : ℝ → ℝ, ∃ Y : ℝ → (ℝ × ℝ) × (ℝ × ℝ),
      (∀ n, S (t n) = s n ∧ Wp (t n) = w n ∧ Y (t n) = y n) ∧
      Tendsto S (𝓝[>] 0) (𝓝 0) ∧ Tendsto Wp (𝓝[>] 0) (𝓝 k) ∧
      (∀ᶠ t in 𝓝[>] 0, 0 < S t) ∧
      (∀ᶠ t in 𝓝[>] 0, Attains rho (t,Wp t) (Y t)) ∧
      Tendsto (fun t => (((Wp t-W t)/S t : ℝ) : EReal)) (𝓝[>] 0) (𝓝 L) := by
  classical
  let F := 𝓝[>] (0:ℝ)
  let wd (t : ℝ) := W t + defaultOffset L t
  have hwd : Tendsto wd F (𝓝 k) := by simpa only [add_zero] using hW.add (defaultOffset_tendsto L)
  have hId : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  unfold IsContactCurve at hC
  have hExists : ∀ᶠ t in F, ∃ y, Attains rho (t,wd t) y := by
    filter_upwards [hPos,(hId.prodMk_nhds hwd).eventually hC] with t hPos hC
    obtain ⟨y,hy,hEq,_⟩ := hC hPos
    exact ⟨y,hy,hEq⟩
  let yd (t : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
    if h : ∃ a, Attains rho (t,wd t) a then Classical.choose h else 0
  have hyd : ∀ᶠ t in F, Attains rho (t,wd t) (yd t) := by
    filter_upwards [hExists] with t h
    simpa only [yd,dite_eq_left h] using Classical.choose_spec h
  let sd (t : ℝ) := t^2
  have hsd : Tendsto sd F (𝓝 0) := by simpa only [zero_pow (by decide : 2 ≠ 0)] using hId.pow 2
  let data (n : ℕ) := (s n,w n,y n)
  let fallback (t : ℝ) := (sd t, wd t, yd t)
  let path := extendScale t data fallback
  have hTrace (n : ℕ) : path (t n) = data n := extendScale_at ht _ _ n
  refine ⟨fun t => (path t).1,fun t => (path t).2.1,fun t => (path t).2.2,?_,?_,?_,?_,?_,?_⟩
  · intro n
    simp only [hTrace,data,and_self]
  · intro U hU
    exact eventually_extendScale (x := data) (f := fallback) (P := fun _ v => v.1 ∈ U) ht htPos (hs hU) (hsd hU)
  · intro U hU
    exact eventually_extendScale (x := data) (f := fallback) (P := fun _ v => v.2.1 ∈ U) ht htPos (hw hU) (hwd hU)
  · apply eventually_extendScale (x := data) (f := fallback) (P := fun _ v => 0 < v.1) ht htPos
      (Eventually.of_forall hsPos)
    exact hPos.mono fun t ht => pow_pos ht 2
  · exact eventually_extendScale (x := data) (f := fallback) (P := fun t v => Attains rho (t,v.2.1) v.2.2) ht htPos
      (Eventually.of_forall hy) hyd
  · intro U hU
    apply eventually_extendScale (x := data) (f := fallback) (P := fun t v => (((v.2.1-W t)/v.1 : ℝ) : EReal) ∈ U)
      ht htPos (hRate hU)
    have hDefault : ∀ᶠ t : ℝ in F, ((defaultOffset L t / t^2 : ℝ) : EReal) ∈ U :=
      defaultRate L hU
    simpa only [fallback,wd,sd,add_sub_cancel_left] using hDefault


/-- Weighted integral of the depth profile at a relative offset. -/
def contactProfileMass (H D k G L : ℝ) : ℝ :=
  (8*D*k/G)*contactProfileIntegral H D (H*D/(H+D)) L

private theorem contact_profile_saturates {H D k G L : ℝ} (hH : 0 < H) (hD : 0 < D)
    (hG : 0 < G) (hL : √(1/H+1/D) ≤ L) :
    contactProfileMass H D k G L = 32*k/(3*G*√H) := by
  have hL0 : 0 ≤ L := (Real.sqrt_nonneg _).trans hL
  have hInt : contactProfileIntegral H D (H*D/(H+D)) L = 4/(3*D*√H) := by
    simpa only [contactProfileIntegral,max_eq_right hL0,max_eq_left (neg_nonpos.mpr hL0),
      mul_zero,zero_mul,add_zero,and_comm] using (weighted_integral_cut_endpoints hH hD).2 hL
  rw [contactProfileMass,hInt]
  field_simp [hG.ne',hD.ne',(Real.sqrt_pos.2 hH).ne']
  ring

private theorem contact_profile_active_endpoint {H D k G : ℝ} (hH : 0 < H) (hD : 0 < D)
    (hG : 0 < G) :
    Tendsto (fun l : ℝ => l*contactProfileMass H D k G (-l)) atTop (𝓝 (2*k/(G*H))) := by
  let a := H*D/(H+D)
  have ha : 0 < a := by dsimp [a]; positivity
  have hConst : (8*D*k/G)*(1/(4*a*(H+D))) = 2*k/(G*H) := by
    dsimp [a]
    field_simp [hG.ne',hH.ne',hD.ne',(add_pos hH hD).ne']
    ring
  rw [← hConst]
  apply ((weighted_active_profile_endpoint hH hD ha).const_mul (8*D*k/G)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  simp only [contactProfileMass,contactProfileIntegral,neg_neg,max_eq_right hl.le,
    max_eq_left (neg_nonpos.mpr hl.le),sub_nonpos]
  ring


private def normalizedBranchMass (rho t s w : ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (volume (branchDisagreementEvent rho w (s^2) y.2 t)).toReal/(t*s^3)

private theorem weighted_profile_error_tendsto {A : Type*} {f : Filter A}
    {H D k G : ℝ} (hH : 0 < H) (hD : 0 < D) (hG : 0 < G)
    {q M : A → ℝ} {L : EReal} (hq : Tendsto (fun t => (q t : EReal)) f (𝓝 L))
    (hNegative : L = ⊥ → Tendsto (fun t => -q t*M t) f (𝓝 (2*k/(G*H))))
    (hPositive : L = ⊤ → Tendsto M f (𝓝 (32*k/(3*G*√H))))
    (hFinite : ∀ l : ℝ, L = (l : EReal) → Tendsto M f (𝓝 (contactProfileMass H D k G l))) :
    Tendsto (fun t => (1+max 0 (-q t))*|M t-contactProfileMass H D k G (q t)|)
      f (𝓝 0) := by
  induction L using EReal.rec with
  | bot =>
    have hqNeg : Tendsto (fun t => -q t) f atTop :=
      tendsto_neg_atBot_atTop.comp (EReal.tendsto_coe_nhds_bot_iff.mp hq)
    have hMass := hNegative rfl
    have hProfile := (contact_profile_active_endpoint (k := k) hH hD hG).comp hqNeg
    change Tendsto (fun t => -q t*contactProfileMass H D k G (-(-q t))) f _ at hProfile
    simp only [neg_neg] at hProfile
    have hDiff := (hMass.sub hProfile).abs
    rw [sub_self,abs_zero] at hDiff
    have hFactor := (tendsto_inv_atTop_zero.comp hqNeg).const_add 1
    rw [add_zero] at hFactor
    have hResult := hFactor.mul hDiff
    rw [mul_zero] at hResult
    apply hResult.congr'
    filter_upwards [hqNeg.eventually_gt_atTop 0] with t ht
    change 0 < -q t at ht
    change (1+(-q t)⁻¹)*|-q t*M t-(-q t)*contactProfileMass H D k G (q t)| = _
    rw [max_eq_right ht.le,← mul_sub,abs_mul,abs_of_pos ht,← mul_assoc]
    congr 1
    rw [add_mul, one_mul, inv_mul_cancel₀ ht.ne',add_comm]
  | top =>
    have hqPos := EReal.tendsto_coe_nhds_top_iff.mp hq
    have hMass := hPositive rfl
    have hDiff := (hMass.sub_const (32*k/(3*G*√H))).abs
    rw [sub_self,abs_zero] at hDiff
    apply hDiff.congr'
    filter_upwards [hqPos.eventually_gt_atTop (√(1/H+1/D))] with t ht
    have hqt : 0 ≤ q t := (Real.sqrt_nonneg _).trans ht.le
    simp only [max_eq_left (neg_nonpos.mpr hqt),add_zero,one_mul,
      contact_profile_saturates hH hD hG ht.le]
  | coe l =>
    have hqReal := EReal.tendsto_coe.mp hq
    have ha : 0 ≤ H*D/(H+D) := by positivity
    have hc := (continuous_contact_profile hH hD ha).continuousAt.tendsto.comp hqReal
    have hProfile : Tendsto (fun t => contactProfileMass H D k G (q t))
        f (𝓝 (contactProfileMass H D k G l)) := hc.const_mul _
    have hDiff := ((hFinite l rfl).sub hProfile).abs
    rw [sub_self,abs_zero] at hDiff
    have hFactor := ((tendsto_const_nhds (x := (0:ℝ))).max hqReal.neg).const_add 1
    simpa only [mul_zero] using hFactor.mul hDiff

/-- A weighted approximation for the signed disagreement across the moving contact curve,
uniform over the offset and the attaining reference. -/
theorem uniform_contact_branch_profile
    {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    ∃ W : ℝ → ℝ, W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      (∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, contactHessian rho p y = contactInfimum rho p ∧
          ∀ z ∈ cappedUnitDirections, contactHessian rho p z = contactInfimum rho p →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ {t s w : ℝ}, 0 < t → t < δ →
        0 < s → s < δ → |w-k| < δ →
        ∀ {y : (ℝ × ℝ) × (ℝ × ℝ)}, y ∈ cappedUnitDirections →
          contactHessian rho (t,w) y = contactInfimum rho (t,w) →
          let q := (w-W t)/s
          (1+max 0 (-q))*|((volume (branchDisagreementEvent rho w (s^2) y.2 t)).toReal /
            (t*s^3))-contactProfileMass H D k G q| < ε := by
  intro H D k G
  obtain ⟨hRho,hA,_,hD,hk,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  change 0 < D at hD
  have hH : 0 < H := by dsimp [H]; positivity
  have hG : 0 < G := by
    obtain ⟨_,_,hP,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hP
  obtain ⟨W,hW₀,hWD,hContact,hFinite⟩ := finite_relative_branch_limit hRoot
  obtain ⟨U,hU₀,hUD,hUC,hPositive⟩ := unbounded_inactive_branch_limit hRoot
  obtain ⟨V,hV₀,hVD,hVC,hNegative⟩ := strongly_active_branch_limit hRoot
  let F := 𝓝[>] (0:ℝ)
  have hW : Tendsto W F (𝓝 k) := by
    change W 0 = k at hW₀
    rw [← hW₀]
    exact hWD.continuousAt.continuousWithinAt
  have hU : Tendsto U F (𝓝 k) := by
    change U 0 = k at hU₀
    rw [← hU₀]
    exact hUD.continuousAt.continuousWithinAt
  have hV : Tendsto V F (𝓝 k) := by
    change V 0 = k at hV₀
    rw [← hV₀]
    exact hVD.continuousAt.continuousWithinAt
  have hWU : W =ᶠ[F] U := contactCurve_eventuallyEq hW hU hContact hUC
  have hWV : W =ᶠ[F] V := contactCurve_eventuallyEq hW hV hContact hVC
  let error (t s w : ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
    let q := (w-W t)/s
    (1+max 0 (-q))*|normalizedBranchMass rho t s w y-contactProfileMass H D k G q|
  refine ⟨W,hW₀,hWD,hContact,?_⟩
  intro ε hε
  suffices h : ∃ δ > 0, ∀ {t s w : ℝ}, 0 < t → t < δ → 0 < s → s < δ → |w-k| < δ →
      ∀ {y : (ℝ × ℝ) × (ℝ × ℝ)}, Attains rho (t,w) y → error t s w y < ε by
    obtain ⟨δ,hδ,h⟩ := h
    refine ⟨δ,hδ,?_⟩
    intro t s w ht htδ hs hsδ hw y hy heq
    exact h ht htδ hs hsδ hw ⟨hy,heq⟩
  by_contra! hBad
  obtain ⟨δ,_,hδ,hδlim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose t s w ht₀ ht hs₀ hs hw y hy herr using fun n => hBad (δ n) (hδ n)
  have htlim : Tendsto t atTop F := tendsto_nhdsWithin_iff.2
    ⟨squeeze_zero (fun n => (ht₀ n).le) (fun n => (ht n).le) hδlim,Eventually.of_forall ht₀⟩
  have hslim : Tendsto s atTop (𝓝 0) :=
    squeeze_zero (fun n => (hs₀ n).le) (fun n => (hs n).le) hδlim
  have hwlim : Tendsto w atTop (𝓝 k) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hδlim
    rw [Real.dist_eq]
    exact (hw n).le
  obtain ⟨i,hi,hinv⟩ := strictMono_subseq_of_tendsto_atTop htlim.inv_tendsto_nhdsGT_zero
  have hti : Function.Injective (t ∘ i) := fun a b h => hinv.injective (congrArg Inv.inv h)
  obtain ⟨L,j,hj,hRate⟩ := CompactSpace.tendsto_subseq
    (fun n => (((w (i n)-W (t (i n)))/s (i n) : ℝ) : EReal))
  let seq := i ∘ j
  have hseq : Tendsto seq atTop atTop := (hi.comp hj).tendsto_atTop
  have htseq : Tendsto (t ∘ seq) atTop F := htlim.comp hseq
  obtain ⟨S,Wp,Y,hTrace,hS,hWp,hS0,hY,hq⟩ := extend_contact_path hW hContact
    (t := t ∘ seq) (s := s ∘ seq) (w := w ∘ seq) (y := y ∘ seq)
    (hti.comp hj.injective) (fun n => ht₀ (seq n)) (hslim.comp hseq) (hwlim.comp hseq)
    (fun n => hs₀ (seq n)) (fun n => hy (seq n)) hRate
  let q (t : ℝ) := (Wp t-W t)/S t
  let M (t : ℝ) := normalizedBranchMass rho t (S t) (Wp t) (Y t)
  have hError : Tendsto (fun t => error t (S t) (Wp t) (Y t)) F (𝓝 0) := by
    apply weighted_profile_error_tendsto hH hD hG (q := q) (M := M) hq
    · intro hL
      have hNeg : Tendsto (fun t => -q t) F atTop :=
        tendsto_neg_atBot_atTop.comp (EReal.tendsto_coe_nhds_bot_iff.mp (hL ▸ hq))
      have hVRate : Tendsto (fun t => (V t-Wp t)/S t) F atTop := by
        apply hNeg.congr'
        filter_upwards [hWV] with t ht
        rw [← ht]
        exact (neg_div _ _).symm.trans (by rw [neg_sub])
      have hLimit := hNegative hWp hS hS0 hVRate hY
      apply hLimit.congr'
      filter_upwards [hWV,hS0,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)]
        with t ht hs ht0
      rw [← ht]
      unfold q M normalizedBranchMass
      have ht0' : t ≠ 0 := (mem_Ioi.mp ht0).ne'
      field_simp [ht0',hs.ne']
      ring
    · intro hL
      have hURate : Tendsto (fun t => (Wp t-U t)/S t) F atTop := by
        apply (EReal.tendsto_coe_nhds_top_iff.mp (hL ▸ hq)).congr'
        filter_upwards [hWU] with t ht
        change q t = _
        rw [← ht]
      exact hPositive hWp hS hS0 hURate hY
    · intro l hL
      have hr : Tendsto q F (𝓝 l) := EReal.tendsto_coe.mp (hL ▸ hq)
      have hLimit := hFinite hWp hS hS0 hr hY
      have hCoeff : 2*H*D/(H+D) = 2*(H*D/(H+D)) := by ring
      change Tendsto M F (𝓝 ((8*D*k/G)*∫ p : ℝ × ℝ, if p.1-p.2 ≤ max 0 l ∧
        H*p.1^2+D*p.2^2+(2*H*D/(H+D))*max 0 (-l)*(p.2-p.1)<1 then |p.2| else 0))
        at hLimit
      rw [hCoeff] at hLimit
      exact hLimit
  have hSeqError : Tendsto (fun n => error (t (seq n)) (s (seq n)) (w (seq n)) (y (seq n)))
      atTop (𝓝 0) := by
    apply (hError.comp htseq).congr
    intro n
    obtain ⟨hs,hw,hy⟩ := hTrace n
    simp only [Function.comp_apply] at hs hw hy ⊢
    rw [hs,hw,hy]
  obtain ⟨n,hn⟩ := (hSeqError.eventually (Iio_mem_nhds hε)).exists
  exact (not_lt_of_ge (herr (seq n))) hn

end

end ContactBranchUniformProfile
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
