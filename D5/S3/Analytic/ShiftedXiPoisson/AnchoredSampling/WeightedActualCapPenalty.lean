/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedActualCapPenalty
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedActualCapPenalty
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Taylor]
   utility: none
   digest: Uniform two-sided weighted cap cost on the actual clipping distance. -/

import D5.S3.Analytic.Asymptotics.StationarySliceTaylor
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedQuadraticCapPenalty

/-! The positive tolerance offset gives an interior stationary root. The negative offset
retains the endpoint and contributes a first-order term in the clipping distance. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set Asymptotics
open scoped ContDiff Topology

private theorem sliceTaylor {f : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hf : ContDiffOn ℝ 2 f (uIcc a b)) (hd : DifferentiableAt ℝ f a) :
    ∃ c ∈ uIoo a b, f b - f a - deriv f a * (b - a) =
      iteratedDeriv 2 f c * (b - a) ^ 2 / 2 := by
  obtain ⟨c, hc, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hab hf
  have hu := uniqueDiffOn_uIcc hab
  have ha : a ∈ uIcc a b := left_mem_uIcc
  have hderiv : derivWithin f (uIcc a b) a = deriv f a :=
    hd.hasDerivAt.hasDerivWithinAt.derivWithin (hu a ha)
  have ht : taylorWithinEval f 1 (uIcc a b) a b = f a + deriv f a * (b - a) := by
    rw [taylorWithinEval_succ f 0, taylor_within_zero_eval, iteratedDerivWithin_one, hderiv]
    simp [smul_eq_mul, mul_comm]
  rw [ht] at he
  refine ⟨c, hc, ?_⟩
  have he' : f b - (f a + deriv f a * (b - a)) =
      iteratedDeriv 2 f c * (b - a) ^ 2 / 2 := by simpa using he
  linarith only [he']

private theorem jointSliceRemainder {ι : Type*} {l : Filter ι} {F : ℝ × ℝ → ℝ} {δ a b : ι → ℝ} {K : ℝ}
    (hF : ContDiffAt ℝ 2 F (0, 0))
    (hd : Tendsto δ l (𝓝 0)) (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0))
    (hK : Tendsto (fun p : ℝ × ℝ => iteratedDeriv 2 (fun y => F (p.1, y)) p.2)
      (𝓝 (0, 0)) (𝓝 K)) :
    (fun p => F (δ p, b p) - F (δ p, a p) -
      deriv (fun y => F (δ p, y)) (a p) * (b p - a p) -
      K / 2 * (b p - a p) ^ 2) =o[l] (fun p => (b p - a p) ^ 2) := by
  refine isLittleO_iff.2 (fun η hη => ?_)
  have hclose := hK.eventually (Metric.ball_mem_nhds K (show 0 < 2 * η by positivity))
  have hboth := (hF.eventually (by simp)).and hclose
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hboth
  have hδ := hd.eventually (Metric.ball_mem_nhds 0 hε)
  have haε := ha.eventually (Metric.ball_mem_nhds 0 hε)
  have hbε := hb.eventually (Metric.ball_mem_nhds 0 hε)
  filter_upwards [hδ, haε, hbε] with p hp hpa hpb
  by_cases hab : a p = b p
  · simp [hab]
  have hsegment (y : ℝ) (hy : y ∈ uIcc (a p) (b p)) :
      (δ p, y) ∈ Metric.ball ((0, 0) : ℝ × ℝ) ε := by
    change dist (δ p, y) ((0, 0) : ℝ × ℝ) < ε
    rw [Prod.dist_eq]
    change dist (δ p) 0 < ε at hp
    refine max_lt hp ?_
    change dist (a p) 0 < ε at hpa
    change dist (b p) 0 < ε at hpb
    rw [Real.dist_eq, sub_zero, abs_lt] at hpa hpb ⊢
    exact ⟨(lt_min hpa.1 hpb.1).trans_le hy.1, hy.2.trans_lt (max_lt hpa.2 hpb.2)⟩
  have hinterval : ContDiffOn ℝ 2 (fun y => F (δ p, y)) (uIcc (a p) (b p)) := by
    intro y hy
    have hFy : ContDiffAt ℝ 2 F (δ p, y) := (hball (hsegment y hy)).1
    exact (hFy.comp y (by fun_prop)).contDiffWithinAt
  have hleft : DifferentiableAt ℝ (fun y => F (δ p, y)) (a p) :=
    ((show ContDiffAt ℝ 2 F (δ p, a p) from (hball (hsegment _ left_mem_uIcc)).1).comp
      (a p) (by fun_prop)).differentiableAt (by norm_num)
  obtain ⟨c, hc, hTaylor⟩ := sliceTaylor hab hinterval hleft
  have hsmall := (hball (hsegment c (uIoo_subset_uIcc_self hc))).2
  change dist (iteratedDeriv 2 (fun y => F (δ p, y)) c) K < 2 * η at hsmall
  rw [hTaylor, show iteratedDeriv 2 (fun y => F (δ p, y)) c * (b p - a p) ^ 2 / 2 -
      K / 2 * (b p - a p) ^ 2 =
      ((iteratedDeriv 2 (fun y => F (δ p, y)) c - K) / 2) * (b p - a p) ^ 2 by ring,
    norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
    div_le_iff₀ (by norm_num)]
  rw [Real.dist_eq, mul_comm] at hsmall
  exact hsmall.le


open Filter
open scoped ContDiff Topology

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedActualCapPenalty

open WeightedTransitionAnalytic (signedCost signedCost_analytic innerEquation)
open WeightedTransitionQuadratic (scaleOneInnerCost)
open WeightedTransitionInnerCurvature (correctionU correctionV correction_analytic signed_cost_factor)

private theorem reducedSlope {α β δ velocity : ℝ} {X : ℝ → ℝ}
    (hX : HasDerivAt X velocity 0)
    (hx : 0 < X 0) (hx₁ : X 0 < 1)
    (hstat : innerEquation α β (δ, (X 0, 0)) = 0) :
    HasDerivAt (fun q : ℝ => signedCost α β (δ, (X q, q)))
      (-δ * ((4 - X 0) / (1 - X 0))) 0 := by
  let P : ℝ → ℝ × (ℝ × ℝ) := fun q => (δ, (X q, q))
  have hP : DifferentiableAt ℝ P 0 :=
    (differentiableAt_const δ).prodMk (hX.differentiableAt.prodMk differentiableAt_id)
  have hgap : X 0 < 1 - (0 : ℝ) ^ 2 := by simpa using hx₁
  have hs := signedCost_analytic (α := α) (β := β) (p := (δ, (X 0, 0))) hx hx₁ hgap
  have hcs := correction_analytic (α := α) (β := β) (p := (δ, (X 0, 0))) hx hx₁ hgap
  have hg : DifferentiableAt ℝ (fun x => signedCost α β (δ, (x, 0))) (X 0) := by
    let Q : ℝ → ℝ × (ℝ × ℝ) := fun x => (δ, (x, 0))
    change DifferentiableAt ℝ (signedCost α β ∘ Q) (X 0)
    exact (hs.differentiableAt (by simp)).comp (X 0) (show DifferentiableAt ℝ Q (X 0) by dsimp [Q]; fun_prop)
  have hbase : HasDerivAt (fun q => signedCost α β (δ, (X q, 0))) 0 0 := by
    have hd := hg.hasDerivAt
    change HasDerivAt _ (innerEquation α β (δ, (X 0, 0))) _ at hd
    rw [hstat] at hd
    simpa only [Function.comp_def, zero_mul] using hd.comp 0 hX
  have hU : DifferentiableAt ℝ (correctionU α β ∘ P) 0 :=
    (hcs.1.differentiableAt (by simp)).comp 0 hP
  have hV : DifferentiableAt ℝ (correctionV ∘ P) 0 :=
    (hcs.2.differentiableAt (by simp)).comp 0 hP
  have hq := hasDerivAt_id (0 : ℝ)
  have hquad : HasDerivAt (fun q : ℝ => q ^ 2 * correctionU α β (P q)) 0 0 := by
    simpa [Function.comp_def, Pi.mul_apply, Pi.pow_apply] using (hq.fun_pow 2).fun_mul hU.hasDerivAt
  have hlin : HasDerivAt (fun q : ℝ => δ * q * correctionV (P q))
      (δ * correctionV (P 0)) 0 := by
    simpa [Function.comp_def, Pi.mul_apply] using (hq.const_mul δ).fun_mul hV.hasDerivAt
  have hv : correctionV (P 0) = (4 - X 0) / (1 - X 0) := by
    change correctionV (0, (X 0, 0)) = _
    exact (WeightedMovingScalePenalty.correction_value_at_origin (α := α) (β := β) hx₁).2
  have hgape : ContinuousAt (fun q : ℝ => 1 - q ^ 2 - X q) 0 := by
    exact (by fun_prop : ContinuousAt (fun q : ℝ => 1 - q ^ 2) 0).sub hX.continuousAt
  have hlegal := hgape.eventually (Ioi_mem_nhds (show 0 < 1 - (0 : ℝ)^2 - X 0 by simpa using sub_pos.mpr hx₁))
  have hpositive := hX.continuousAt.eventually (Ioi_mem_nhds hx)
  have he : (fun q : ℝ => signedCost α β (δ, (X q, 0)) + q ^ 2 * correctionU α β (P q) -
      δ * q * correctionV (P q)) =ᶠ[𝓝 (0 : ℝ)] fun q => signedCost α β (δ, (X q, q)) := by
    filter_upwards [hlegal, hpositive] with q hq hpos
    have hs : 1 - X q ≠ 0 := by
      show 1 - X q ≠ 0
      change 0 < 1 - q ^ 2 - X q at hq
      nlinarith only [hq, sq_nonneg q]
    have hv : 1 - q ^ 2 ≠ 0 := by
      change 0 < 1 - q ^ 2 - X q at hq
      exact (show 0 < 1 - q ^ 2 by linarith only [hq, hpos]).ne'
    have hd : 1 - X q - q ^ 2 ≠ 0 := by
      change 0 < 1 - q ^ 2 - X q at hq
      exact (show 0 < 1 - X q - q ^ 2 by linarith only [hq]).ne'
    have h := signed_cost_factor α δ (scaleOneInnerCost α β (X q)) (X q) q hs hv hd
    change signedCost α β (δ, (X q, q)) - signedCost α β (δ, (X q, 0)) =
      q ^ 2 * correctionU α β (P q) - δ * q * correctionV (P q) at h
    linarith only [h]
  simpa only [zero_add, zero_sub, hv, neg_mul] using ((hbase.add hquad).sub hlin).congr_of_eventuallyEq he.symm

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedActualCapPenalty

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedActualCapPenalty

open AnchoredSamplingWeightedOuter (weightedCost weighted_outer_endpoint_criterion)
open AnchoredSamplingUniqueness (legalRatios)
open WeightedTransitionAnalytic (signedCost signedCost_analytic innerEquation inner_minimizer_stationary)
open WeightedTransitionQuadratic (scaleOneInnerCost)
open WeightedTransitionInnerCurvature (correctionU)
open WeightedMovingScalePenalty
  (optimal_root_with_cap analytic_inner_slice reduced_cost_of_capped_minimum
    correction_value_at_origin unit_outer_root_approximation reduced_cost_joint_remainder)
open WeightedQuadraticCapPenalty (reduced_optimum_stationary)
open D5.S3.Analytic.Asymptotics.StationarySliceTaylor
  (baselineCurvature continuousSliceSecondDerivative)

/-- The normalized cap penalty has a two-sided remainder on the actual clipping scale. -/
theorem weighted_actual_cap_penalty {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (opt : ℝ × ℝ → ℝ × ℝ)
    (hopt : ∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Iic α, opt p ∈ legalRatios ∧ IsMinOn
      (fun z : ℝ × ℝ => weightedCost α β (α - p.2) p.1 z.1 z.2) legalRatios (opt p)) :
    let x := (opt (1, 0)).1
    let s := 1 - x
    let D := 4 * scaleOneInnerCost α β x + α * (2 - x)
    let C := s / D
    let K := (4 - x) * D / s ^ 2
    let m := fun p : ℝ × ℝ => weightedCost α β (α - p.2) p.1 (opt p).1 (opt p).2
    let d := fun p : ℝ × ℝ => max (√(1 - p.1) - √(1 - (opt (1, p.2)).2)) 0
    let n := fun p : ℝ × ℝ => max (-p.2) 0
    (fun p => m p / p.1 ^ 3 - m (1, p.2) - K / 2 * d p ^ 2 - K * C * (n p * d p))
      =o[𝓝[Ioc (0 : ℝ) 1 ×ˢ Iic α] ((1, 0) : ℝ × ℝ)]
      (fun p => d p ^ 2 + n p * d p) := by
  dsimp only
  let l := 𝓝[Ioc (0 : ℝ) 1 ×ˢ Iic α] ((1, 0) : ℝ × ℝ)
  let x := (opt (1, 0)).1
  let s := 1 - x
  let D := 4 * scaleOneInnerCost α β x + α * (2 - x)
  let C := s / D
  let K := (4 - x) * D / s ^ 2
  let m : ℝ × ℝ → ℝ := fun p => weightedCost α β (α - p.2) p.1 (opt p).1 (opt p).2
  let δ : ℝ × ℝ → ℝ := Prod.snd
  let r : ℝ × ℝ → ℝ := fun p => √(1 - p.1)
  let a : ℝ → ℝ := fun δ => √(1 - (opt (1, δ)).2)
  let b : ℝ × ℝ → ℝ := fun p => max (r p) (a (δ p))
  let d : ℝ × ℝ → ℝ := fun p => b p - a (δ p)
  let n : ℝ × ℝ → ℝ := fun p => max (-δ p) 0
  have hdEq (p : ℝ × ℝ) : d p = max (r p - a (δ p)) 0 := by
    simp only [d, b, ← max_sub_sub_right, sub_self]
  change (fun p => m p / p.1 ^ 3 - m (1, δ p) -
    K / 2 * (max (r p - a (δ p)) 0) ^ 2 - K * C * (n p * max (r p - a (δ p)) 0))
    =o[l] (fun p => (max (r p - a (δ p)) 0) ^ 2 + n p * max (r p - a (δ p)) 0)
  simp_rw [← hdEq]
  have h1 : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hunit (δ : ℝ) (hδ : δ ≤ α) := hopt (1, δ) ⟨h1, hδ⟩
  obtain ⟨hC, ha₀, happrox⟩ := unit_outer_root_approximation hα hβ hunit
  change 0 < C at hC
  change a 0 = 0 at ha₀
  have hzero := hunit 0 hα.le
  have hx : x ∈ Ioo 0 1 := ⟨hzero.1.1, hzero.1.2.1.trans_le hzero.1.2.2⟩
  have hbaseline := inner_minimizer_stationary hα hβ hα.le hzero.1 hzero.2
  change innerEquation α β (0, (x, a 0)) = 0 at hbaseline
  rw [ha₀] at hbaseline
  obtain ⟨X, hX₀, hX, hstat⟩ := analytic_inner_slice hα hβ hx hbaseline
  let F : ℝ × ℝ → ℝ := fun p => signedCost α β (p.1, (X p, p.2))
  have hF : ContDiffAt ℝ 2 F (0, 0) := by
    have hS := signedCost_analytic (α := α) (β := β) (p := (0, (x, 0))) hx.1 hx.2
      (by simpa using hx.2)
    let P : ℝ × ℝ → ℝ × (ℝ × ℝ) := fun p => (p.1, (X p, p.2))
    have hP : ContDiffAt ℝ ω P (0, 0) := contDiffAt_fst.prodMk (hX.prodMk contDiffAt_snd)
    have hS' : ContDiffAt ℝ ω (signedCost α β) (P (0, 0)) := by simpa [P, hX₀] using hS
    exact (hS'.comp ((0, 0) : ℝ × ℝ) hP).of_le (by simp)
  obtain ⟨hU, hV⟩ := correction_value_at_origin (α := α) (β := β) hx.2
  have hU' : correctionU α β (0, (x, 0)) = K / 2 := by
    change _ = (4 - x) * D / s ^ 2 / 2
    rw [hU]
    dsimp only [D, s]
    rw [div_div, mul_comm ((1 - x)^2) 2]
  have hbase : (fun q => F (0, q) - F (0, 0) - K / 2 * q ^ 2) =o[𝓝[>] (0 : ℝ)]
      (fun q => q ^ 2) := by
    let l₀ := 𝓝[>] (0 : ℝ)
    have hqT : Tendsto id l₀ (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hqpos : ∀ᶠ q in l₀, 0 ≤ q := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with q hq
      exact (show 0 < q from hq).le
    have h := reduced_cost_joint_remainder (l := l₀) (d := fun _ => 0) (a := fun q => q)
      (b := fun _ => 0) (radius := fun q => q) hα hβ hx hU' hV hX₀ hX.continuousAt hstat
      tendsto_const_nhds hqT tendsto_const_nhds (Eventually.of_forall fun _ => hα.le)
      hqpos (Eventually.of_forall fun _ => le_rfl) (isBigO_zero _ _) (isBigO_refl _ l₀)
      (isBigO_zero _ _)
    simpa [F] using h
  have hK : Tendsto (fun p : ℝ × ℝ => iteratedDeriv 2 (fun y => F (p.1, y)) p.2)
      (𝓝 (0, 0)) (𝓝 K) := by
    have hcurv := baselineCurvature hF hbase
    rw [show 2 * (K / 2) = K by ring] at hcurv
    simpa only [hcurv] using (continuousSliceSecondDerivative hF).tendsto
  have hδ : Tendsto δ l (𝓝 0) := continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hr : Tendsto r l (𝓝 0) := by
    have hc : ContinuousAt r (1, 0) := by dsimp only [r]; fun_prop
    simpa [r] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have ha : Tendsto (a ∘ δ) l (𝓝 0) := by
    have hp : Tendsto (fun p => max (C * δ p) 0) l (𝓝 (0 : ℝ)) := by
      simpa using (hδ.const_mul C).max (tendsto_const_nhds (x := (0 : ℝ)))
    have hh : (fun p => a (δ p) - max (C * δ p) 0) =o[l] δ := happrox.comp_tendsto hδ
    simpa only [Function.comp_def, add_zero, sub_add_cancel] using
      (hh.tendsto_zero_of_tendsto hδ).add hp
  have hb : Tendsto b l (𝓝 0) := by simpa [b, Function.comp_def] using hr.max ha
  have hlegal : ∀ᶠ p in l, p ∈ Ioc (0 : ℝ) 1 ×ˢ Iic α := self_mem_nhdsWithin
  have haStat := (hδ.prodMk_nhds ha).eventually hstat
  have hbStat := (hδ.prodMk_nhds hb).eventually hstat
  have haLocal := (hδ.prodMk_nhds ha).eventually hstat.eventually_nhds
  have hzeroStat := (hδ.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))).eventually hstat
  have hXzero := (hδ.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))).eventually
    (hX.eventually (by simp))
  let V : ℝ × ℝ → ℝ := fun p => (4 - X (δ p, 0)) / (1 - X (δ p, 0))
  have hD : D ≠ 0 := by
    intro he
    simp [C, he] at hC
  have hKC : K * C = (4 - x) / (1 - x) := by
    dsimp only [C, K, s]
    field_simp [hD, (sub_pos.mpr hx.2).ne']
  have hVT : Tendsto V l (𝓝 (K * C)) := by
    rw [hKC]
    have hXt : Tendsto (fun p => X (δ p, 0)) l (𝓝 x) := by
      simpa only [hX₀, Function.comp_def] using
        hX.continuousAt.tendsto.comp (hδ.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ))))
    exact (tendsto_const_nhds.sub hXt).div (tendsto_const_nhds.sub hXt) (sub_pos.mpr hx.2).ne'
  have hslope : ∀ᶠ p in l, deriv (fun y => F (δ p, y)) (a (δ p)) = n p * V p := by
    filter_upwards [hlegal, haLocal, hzeroStat, hXzero,
      (hδ.prodMk_nhds ha).eventually (hF.eventually (by simp))] with p hp hloc hzeroS hX0 hdf
    have hu := hunit (δ p) hp.2
    by_cases hpos : 0 < δ p
    · have hv : (opt (1, δ p)).2 < 1 :=
        (weighted_outer_endpoint_criterion hα.le hβ (sub_nonneg.mpr hp.2)).2.2
          (by linarith only [hpos]) (opt (1, δ p)) hu
      have hs : HasDerivAt (fun y => F (δ p, y)) 0 (a (δ p)) := by
        have hdiff : DifferentiableAt ℝ (fun y => F (δ p, y)) (a (δ p)) :=
          (hdf.comp (a (δ p)) (by fun_prop)).differentiableAt (by norm_num)
        exact reduced_optimum_stationary hα.le hβ hp.2 hu.1 hu.2 rfl
          (Real.sqrt_pos.mpr (sub_pos.mpr hv)) hloc hdiff
      rw [hs.deriv, show n p = 0 from max_eq_right (neg_nonpos.mpr hpos.le), zero_mul]
    · have ht : α ≤ α - δ p := by linarith only [le_of_not_gt hpos]
      have he := (weighted_outer_endpoint_criterion hα.le hβ (hα.le.trans ht)).2.1.mpr ht
        1 h1 (opt (1, δ p)) hu
      have haZero : a (δ p) = 0 := by simp [a, he]
      have hxd : DifferentiableAt ℝ (fun y => X (δ p, y)) 0 :=
        (hX0.comp 0 (by fun_prop)).differentiableAt (by simp)
      have hXlt : X (δ p, 0) < 1 := by simpa using hzeroS.2.1
      have hd := reducedSlope (α := α) (β := β) hxd.hasDerivAt hzeroS.1 hXlt hzeroS.2.2
      rw [haZero]
      simpa [F, n, V, max_eq_left (neg_nonneg.mpr (le_of_not_gt hpos))] using hd.deriv
  have hmatch : (fun p => m p / p.1 ^ 3 - m (1, δ p)) =ᶠ[l]
      (fun p => F (δ p, b p) - F (δ p, a (δ p))) := by
    filter_upwards [hlegal, haStat, hbStat] with p hp haS hbS
    have ho := hopt p hp
    have hu := hunit (δ p) hp.2
    have hbEq : b p = √(1 - p.1 * (opt p).2) :=
      (optimal_root_with_cap hα.le hβ (sub_nonneg.mpr hp.2) hp.1 hu ho).symm
    have hbCost := reduced_cost_of_capped_minimum hα.le hβ hp.2 hp.1 ho.1 ho.2 hbEq
      ⟨hbS.1, hbS.2.1⟩ hbS.2.2
    have haEq : a (δ p) = √(1 - 1 * (opt (1, δ p)).2) := by simp [a]
    have haCost := reduced_cost_of_capped_minimum hα.le hβ hp.2 h1 hu.1 hu.2 haEq
      ⟨haS.1, haS.2.1⟩ haS.2.2
    simp only [one_pow, div_one] at haCost
    exact congrArg₂ (· - ·) hbCost haCost
  have hrm := jointSliceRemainder (F := F) (δ := δ) (a := a ∘ δ) (b := b) hF hδ ha hb hK
  refine isLittleO_iff.2 (fun η hη => ?_)
  have hcoef := hVT.eventually (Metric.ball_mem_nhds (K * C) hη)
  filter_upwards [hrm.bound hη, hcoef, hslope, hmatch] with p hrm hcoef hs hm
  have hd₀ : 0 ≤ d p := sub_nonneg.mpr (le_max_right _ _)
  have hn₀ : 0 ≤ n p := le_max_right _ _
  have hnD := mul_nonneg hn₀ hd₀
  change ‖F (δ p, b p) - F (δ p, a (δ p)) -
    deriv (fun y => F (δ p, y)) (a (δ p)) * d p -
    K / 2 * d p ^ 2‖ ≤ η * ‖d p ^ 2‖ at hrm
  change dist (V p) (K * C) < η at hcoef
  rw [Real.dist_eq, ← Real.norm_eq_abs] at hcoef
  rw [hs] at hrm
  rw [hm]
  have hsum : F (δ p, b p) - F (δ p, a (δ p)) - K / 2 * d p ^ 2 - K * C * (n p * d p) =
      (F (δ p, b p) - F (δ p, a (δ p)) - n p * V p * d p - K / 2 * d p ^ 2) +
        (V p - K * C) * (n p * d p) := by ring
  rw [hsum, Real.norm_of_nonneg (add_nonneg (sq_nonneg _) hnD)]
  calc
    _ ≤ ‖F (δ p, b p) - F (δ p, a (δ p)) - n p * V p * d p - K / 2 * d p ^ 2‖ +
        ‖(V p - K * C) * (n p * d p)‖ := norm_add_le _ _
    _ ≤ η * d p ^ 2 + η * (n p * d p) := by
      rw [norm_mul, Real.norm_of_nonneg hnD]
      rw [Real.norm_of_nonneg (sq_nonneg _)] at hrm
      exact add_le_add hrm (mul_le_mul_of_nonneg_right hcoef.le hnD)
    _ = _ := by ring

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedActualCapPenalty
