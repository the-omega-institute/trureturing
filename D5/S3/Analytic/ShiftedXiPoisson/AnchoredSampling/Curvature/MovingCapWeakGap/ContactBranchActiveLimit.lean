/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchActiveLimit
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchActiveLimit
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Strongly active limit of signed-chart disagreement under a moving cap. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointLimit
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchVariableGeometry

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

open MovingCapWeakGap.ContactMultiplier
open ContactBranchJointLimit ContactBranchVariableGeometry

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveLimit

noncomputable section

private theorem active_energy_level_null {H D a : ℝ} (ha : 0 < a) :
    (volume : Measure (ℝ × ℝ)) {p | (H+D)*p.1^2+2*a*p.2 = 1} = 0 := by
  let level : Set (ℝ × ℝ) := {p | (H+D)*p.1^2+2*a*p.2 = 1}
  have hLevel : MeasurableSet level := measurableSet_eq_fun (by fun_prop) measurable_const
  change (volume.prod volume) level = 0
  apply Measure.measure_prod_null_of_ae_null hLevel
  exact Eventually.of_forall fun u => by
    have hSub : Prod.mk u ⁻¹' level ⊆ {(1-(H+D)*u^2)/(2*a)} := by
      intro v hv
      change (H+D)*u^2+2*a*v = 1 at hv
      apply Set.mem_singleton_iff.mpr
      apply (eq_div_iff (show 2*a ≠ 0 by positivity)).mpr
      linarith only [hv]
    exact measure_mono_null hSub (measure_singleton _)

private theorem active_even_margin_limit
    {s d μ energy : ℝ → ℝ} {H D a u v : ℝ}
    (hS : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t)
    (hD : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < d t)
    (hRatio : Tendsto (fun t => s t/d t) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hMu : Tendsto (fun t => μ t/d t) (𝓝[>] (0:ℝ)) (𝓝 (2*a)))
    (hQuadratic : ∀ η > 0, ∀ᶠ t in 𝓝[>] (0:ℝ),
      |energy t - (H*(s t*u)^2+D*(s t*u+(s t)^2/d t*v)^2+
        μ t*((s t)^2/d t*v))| ≤ η*((s t*u)^2+(s t*u+(s t)^2/d t*v)^2)) :
    Tendsto (fun t => ((s t)^2-energy t)/(s t)^2)
      (𝓝[>] (0:ℝ)) (𝓝 (1-((H+D)*u^2+2*a*v))) := by
  let F := 𝓝[>] (0:ℝ)
  let q (t : ℝ) := u+s t/d t*v
  let model (t : ℝ) := H*u^2+D*(q t)^2+(μ t/d t)*v
  have hQ : Tendsto q F (𝓝 u) := by
    simpa only [zero_mul,add_zero,q] using
      (tendsto_const_nhds (x := u)).add (hRatio.mul_const v)
  have hMod : Tendsto model F (𝓝 ((H+D)*u^2+2*a*v)) := by
    have h := ((tendsto_const_nhds (x := H*u^2)).add ((hQ.pow 2).const_mul D)).add
      (hMu.mul_const v)
    rwa [← add_mul] at h
  have hErr : Tendsto (fun t => energy t/(s t)^2-model t) F (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro δ hδ
    let bound := 1+u^2+(|u|+1)^2
    have hb : 0 < bound := by
      dsimp [bound]
      positivity
    let η := δ/bound
    have hη : 0 < η := div_pos hδ hb
    have hQbound : ∀ᶠ t in F, |q t| < |u|+1 :=
      hQ.abs.eventually (Iio_mem_nhds (lt_add_one _))
    filter_upwards [hQuadratic η hη,hS,hD,hQbound] with t hEst hs hd hq
    have hQsquare : (q t)^2 ≤ (|u|+1)^2 := by
      rw [← sq_abs (q t)]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hq.le
    have hsquare : 0 < (s t)^2 := sq_pos_of_pos hs
    have heq : energy t/(s t)^2-model t =
        (energy t-(H*(s t*u)^2+D*(s t*u+(s t)^2/d t*v)^2+
          μ t*((s t)^2/d t*v)))/(s t)^2 := by
      dsimp [model,q]
      field_simp [hs.ne',hd.ne']

    have hsum : (s t*u)^2+(s t*u+(s t)^2/d t*v)^2 =
        (s t)^2*(u^2+(q t)^2) := by
      dsimp [q]
      field_simp [hd.ne']

    rw [Real.dist_eq,sub_zero,heq,abs_div,abs_of_pos hsquare]
    apply (div_lt_iff₀ hsquare).2
    apply hEst.trans_lt
    rw [hsum, ← mul_assoc, mul_comm η ((s t)^2), mul_assoc, mul_comm δ ((s t)^2)]
    apply mul_lt_mul_of_pos_left _ hsquare
    rw [show δ = η*bound by exact (div_mul_cancel₀ δ hb.ne').symm]
    exact mul_lt_mul_of_pos_left (by dsimp [bound]; linarith only [hQsquare]) hη
  have hEnergy := hErr.add hMod
  simp only [zero_add,sub_add_cancel] at hEnergy
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub hEnergy
  apply h.congr'
  filter_upwards [hS] with t ht
  rw [sub_div,div_self (pow_ne_zero 2 ht.ne')]

private theorem active_gate_volume_limit
    {E : ℝ → Set ((ℝ × ℝ) × ℝ)} {chart : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    {s d : ℝ → ℝ} {H D a G K C : ℝ} (ha : 0 < a) (hG : 0 < G) (hK : 0 ≤ K)
    {V : Set (ℝ × ℝ)} (hV : MeasurableSet V)
    (hVF : (volume : Measure (ℝ × ℝ)) V ≠ ⊤)
    (hE : ∀ᶠ t in 𝓝[>] (0:ℝ), MeasurableSet (E t) ∧ Measurable (chart t)) :
    let slice (t : ℝ) (p : ℝ × ℝ) := Prod.mk (chart t p) ⁻¹' E t
    let width (t : ℝ) (p : ℝ × ℝ) := ((volume : Measure ℝ) (slice t p)).toReal/(t*s t)
    (∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p, ‖width t p‖ ≤ V.indicator (fun _ => C) p) →
    (∀ᶠ t in 𝓝[>] (0:ℝ), d t * (volume (E t)).toReal/(t*(s t)^4) = ∫ p, width t p) →
    (∀ p : ℝ × ℝ, p.2 < 0 → ∀ᶠ t in 𝓝[>] (0:ℝ), slice t p = ∅) →
    (∀ p : ℝ × ℝ, 0 ≤ p.2 → ∃ margin sep mix : ℝ → ℝ,
      (∀ᶠ t in 𝓝[>] (0:ℝ), slice t p = quadraticSliceDisagreement (margin t) (sep t) (mix t) t) ∧
      Tendsto (fun t => margin t/(s t)^2) (𝓝[>] (0:ℝ)) (𝓝 (1-((H+D)*p.1^2+2*a*p.2))) ∧
      Tendsto sep (𝓝[>] (0:ℝ)) (𝓝 G) ∧
      Tendsto (fun t => mix t/s t) (𝓝[>] (0:ℝ)) (𝓝 (K*p.1))) →
    Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0) →
    (∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t) →
    Tendsto (fun t => d t * (volume (E t)).toReal/(t*(s t)^4)) (𝓝[>] (0:ℝ))
      (𝓝 (∫ p : ℝ × ℝ, if 0 ≤ p.2 ∧ (H+D)*p.1^2+2*a*p.2 < 1
        then 4*K/G*|p.1| else 0)) := by
  intro slice width hBound hChange hNeg hNonneg hs hS
  let density (p : ℝ × ℝ) :=
    if 0 ≤ p.2 ∧ (H+D)*p.1^2+2*a*p.2 < 1 then 4*K/G*|p.1| else 0
  have hMeas : ∀ᶠ t in 𝓝[>] (0:ℝ), AEStronglyMeasurable (width t) volume := by
    filter_upwards [hE] with t ht
    have hS : Measurable (fun z : ℝ × ℝ => (volume : Measure ℝ) (Prod.mk z ⁻¹' E t)) :=
      measurable_measure_prodMk_left ht.1
    exact ((hS.comp ht.2).ennreal_toReal.div_const (t*s t)).aestronglyMeasurable
  have hMajorant : Integrable (V.indicator (fun _ => C)) volume :=
    (integrableOn_const hVF).integrable_indicator hV
  have hPointwise : ∀ᵐ p ∂volume, Tendsto (fun t => width t p) (𝓝[>] (0:ℝ)) (𝓝 (density p)) := by
    have hOutside : ∀ᵐ p : ℝ × ℝ ∂volume, (H+D)*p.1^2+2*a*p.2 ≠ 1 :=
      ae_iff.mpr (by simpa only [not_not] using active_energy_level_null (H := H) (D := D) ha)
    filter_upwards [hOutside] with p hp
    by_cases hp₂ : 0 ≤ p.2
    · obtain ⟨margin,sep,mix,heq,hm,hd,hc⟩ := hNonneg p hp₂
      have hL := tendsto_shrinking_disagreement_slice hm hd hc hs hS (sub_ne_zero.mpr hp.symm) hG
      have hValue :
          (if 0 < 1-((H+D)*p.1^2+2*a*p.2) then 4*|K*p.1|/G else 0) = density p := by
        simp only [density,hp₂,true_and,sub_pos,abs_mul,abs_of_nonneg hK]
        split <;> ring
      rw [hValue] at hL
      apply hL.congr'
      filter_upwards [heq] with t heq
      simp only [width,heq]
    · have hVal : density p = 0 := by simp [density,hp₂]
      rw [hVal]
      apply tendsto_const_nhds.congr'
      filter_upwards [hNeg p (lt_of_not_ge hp₂)] with t heq
      simp [width,heq]
  exact (tendsto_integral_filter_of_dominated_convergence (V.indicator (fun _ => C)) hMeas
    (hBound.mono fun _ hb => Eventually.of_forall hb) hMajorant hPointwise).congr'
      (hChange.mono fun _ h => h.symm)

private def activeDepthChart (x : ℝ × ℝ) (s d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (x.1+s*p.1,x.2+s*p.1+s^2/d*p.2)

private theorem active_depth_chart_tends_to {x : ℝ → ℝ × ℝ} {s d : ℝ → ℝ} {k : ℝ}
    (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (k,k)))
    (hs : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0))
    (hRatio : Tendsto (fun t => s t/d t) (𝓝[>] (0:ℝ)) (𝓝 0)) (p : ℝ × ℝ) :
    Tendsto (fun t => activeDepthChart (x t) (s t) (d t) p) (𝓝[>] (0:ℝ)) (𝓝 (k,k)) := by
  have hFst : Tendsto (fun t => (x t).1) (𝓝[>] (0:ℝ)) (𝓝 k) :=
    continuous_fst.continuousAt.tendsto.comp hx
  have hSnd : Tendsto (fun t => (x t).2) (𝓝[>] (0:ℝ)) (𝓝 k) :=
    continuous_snd.continuousAt.tendsto.comp hx
  have hLeft := hFst.add (hs.mul_const p.1)
  have hRight := (hSnd.add (hs.mul_const p.1)).add ((hs.mul hRatio).mul_const p.2)
  rw [show (0:ℝ)*p.1 = 0 by simp, add_zero] at hLeft
  simp only [zero_mul,add_zero] at hRight
  apply (hLeft.prodMk_nhds hRight).congr'
  apply Eventually.of_forall
  intro t
  simp only [activeDepthChart]
  congr 1
  ring

private theorem active_chart_order {x : ℝ × ℝ} {s d : ℝ} (hx : x.1 = x.2)
    (hs : 0 < s) (hd : 0 < d) (p : ℝ × ℝ) :
    (activeDepthChart x s d p).1 ≤ (activeDepthChart x s d p).2 ↔ 0 ≤ p.2 := by
  have hc : 0 < s^2/d := div_pos (sq_pos_of_pos hs) hd
  change x.1+s*p.1 ≤ x.2+s*p.1+s^2/d*p.2 ↔ 0 ≤ p.2
  rw [hx, le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_left hc]

private theorem active_depth_eq_shift (x : ℝ × ℝ) (s d : ℝ) (p : ℝ × ℝ) :
    activeDepthChart x s d p = s • (p.1,p.1+s/d*p.2)+x := by
  apply Prod.ext
  · change x.1+s*p.1 = s*p.1+x.1
    ring
  · change x.2+s*p.1+s^2/d*p.2 = s*(p.1+s/d*p.2)+x.2
    ring

private theorem active_chart_mix_limit {rho k : ℝ}
    (hRoot : anchorRadialNumerator rho = 0) (hRho : rho ∈ Ioo 0 1) (hk : 0 < k)
    {x : ℝ → ℝ × ℝ} (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (k,k)))
    {w : ℝ → ℝ} (hw : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 k))
    {s d : ℝ → ℝ} (hs : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0))
    (hS : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t)
    (hRatio : Tendsto (fun t => s t/d t) (𝓝[>] (0:ℝ)) (𝓝 0)) (p : ℝ × ℝ) :
    Tendsto (fun t =>
      scaledRotatedMixed rho (w t) (t,x t,activeDepthChart (x t) (s t) (d t) p)/s t)
      (𝓝[>] (0:ℝ)) (𝓝 (2*radialCoefficient rho rho 1*k*p.1)) := by
  let q (t : ℝ) := (p.1,p.1+s t/d t*p.2)
  let K := 2*radialCoefficient rho rho 1*k
  have hQ : Tendsto q (𝓝[>] (0:ℝ)) (𝓝 (p.1,p.1)) := by
    have h := (tendsto_const_nhds (x := p.1)).add (hRatio.mul_const p.2)
    simpa only [q,zero_mul,add_zero] using (tendsto_const_nhds (x := p.1)).prodMk_nhds h
  let R := ‖(p.1,p.1)‖+1
  have hR : 0 < R := by dsimp [R]; positivity
  have hBound : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖q t‖ ≤ R :=
    (hQ.norm.eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  have hErr : Tendsto (fun t =>
      scaledRotatedMixed rho (w t) (t,x t,activeDepthChart (x t) (s t) (d t) p)/s t -
        K*(q t).2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro δ hδ
    let η := δ/(R+1)
    have hη : 0 < η := div_pos hδ (by positivity)
    filter_upwards [hBound,variable_centered_mix_error hRoot hRho hk hR.le hx hw hs hS hη]
      with t hBound hEst
    rw [Real.dist_eq,sub_zero,active_depth_eq_shift]
    have h := hEst (q t) hBound
    change |scaledRotatedMixed rho (w t) (t,x t,s t • q t+x t)/s t-K*(q t).2| ≤ η*‖q t‖ at h
    apply h.trans_lt
    calc
      η*‖q t‖ ≤ η*R := mul_le_mul_of_nonneg_left hBound hη.le
      _ < η*(R+1) := mul_lt_mul_of_pos_left (lt_add_one _) hη
      _ = δ := div_mul_cancel₀ _ (by positivity)
  have hQ₂ : Tendsto (fun t => (q t).2) (𝓝[>] (0:ℝ)) (𝓝 p.1) :=
    continuous_snd.continuousAt.tendsto.comp hQ
  simpa only [sub_add_cancel,zero_add,K] using hErr.add (hQ₂.const_mul K)

private theorem active_scaled_support
    {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹))
    {w : ℝ → ℝ} (hw : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 k))
    {x : ℝ → ℝ × ℝ}
    (hX : ∀ᶠ t in 𝓝[>] (0:ℝ),
      let dir := movingJointDirection rho (capAt rho (t,w t)) (w t) (t,x t)
      (depths (t,x t),dir) ∈ cappedUnitDirections ∧
        contactHessian rho (t,w t) (depths (t,x t),dir) = contactInfimum rho (t,w t))
    (hEq : ∀ᶠ t in 𝓝[>] (0:ℝ), (x t).1 = (x t).2)
    {s d : ℝ → ℝ} (hs : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0))
    (hS : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t)
    (hD : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < d t)
    {a : ℝ} (ha : 0 < a)
    (hMu : ∀ᶠ t in 𝓝[>] (0:ℝ), a*d t ≤ (movingGradient rho ((t,w t),x t)).2) :
    ∃ R > 0, ∀ᶠ t in 𝓝[>] (0:ℝ),
      let dir := movingJointDirection rho (capAt rho (t,w t)) (w t) (t,x t)
      ∀ (p : ℝ × ℝ) (b : ℝ),
        (activeDepthChart (x t) (s t) (d t) p,b) ∈ branchDisagreementEvent rho (w t) ((s t)^2) dir t →
          ‖p‖ < R := by
  subst k
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
  let F := 𝓝[>] (0:ℝ)
  let H (t : ℝ) := contactHessian rho (t,w t)
  let Q (t : ℝ) := contactInfimum rho (t,w t)
  let A := anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let G := jointSeparation rho (0,k,k)
  let η := min (5*A) (min D G)/2
  obtain ⟨hRho,hA,_,hDcoef,hk,_,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  have hG : 0 < G := by
    obtain ⟨_,_,hpos,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hpos
  change 0 < A at hA
  change 0 < D at hDcoef
  have hη : 0 < η := half_pos (lt_min (by positivity) (lt_min hDcoef hG))
  have hη₁ : 2*η ≤ 5*A := by dsimp [η]; linarith only [min_le_left (5*A) (min D G)]
  have hη₂ : 2*η ≤ D := by
    dsimp [η]
    linarith only [(min_le_right (5*A) (min D G)).trans (min_le_left D G)]
  have hη₃ : η ≤ G := by
    dsimp [η]
    linarith only [(min_le_right (5*A) (min D G)).trans (min_le_right D G),hG]
  obtain ⟨_,_,α,hα,hModel⟩ := moving_cap_joint_depth_direction_error hRoot η hη
  let R := max (Real.sqrt (1/η)) (1/a)
  have hR : 0 < R := (one_div_pos.2 ha).trans_le (le_max_right _ _)
  refine ⟨R,hR,?_⟩
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have hPath := ht.prodMk_nhds hw
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hSmall : ∀ᶠ t in F, (s t)^2 < α :=
    (hs.pow 2).eventually (Iio_mem_nhds (by simpa using hα))
  filter_upwards [hX,hEq,hS,hD,hMu,hPos,hSmall,hPath.eventually hModel,
    hPath.eventually (moving_cap_contact_observation_independent hRoot)] with
    t hXt hEq hSt hDt hMu htt hSmall hModel hInv
  intro dir p b hb
  let z := activeDepthChart (x t) (s t) (d t) p
  change (depths (t,x t),dir) ∈ cappedUnitDirections ∧
    H t (depths (t,x t),dir) = Q t at hXt
  obtain ⟨y,hy,hyQ,hμ,_,_,hNear⟩ := hModel htt
  obtain ⟨hyDepth,_,_⟩ := hInv htt (depths (t,x t),dir) hXt.1 hXt.2 y hy hyQ
  have hxEq : scaledDepth t y.1 = x t := by
    rw [show y.1 = depths (t,x t) from hyDepth]
    apply Prod.ext <;> dsimp [depths,scaledDepth] <;> field_simp [htt.ne'] <;> ring
  have hClose (θ : ℝ) (hGate : (restoredDepth t z,θ) ∈
      contactSamples (H t) dir (Q t+(s t)^2*t^2)) : ‖p‖ < R := by
    let sample := (restoredDepth t z,angleDirection dir θ)
    have hSample : sample ∈ cappedUnitDirections :=
      ⟨hGate.1,angleDirection_unit hXt.1.2 θ⟩
    have hPass : H t sample < Q t+(s t)^2*t^2 := hGate.2
    have hThreshold : Q t+(s t)^2*t^2 < Q t+α*t^2 :=
      add_lt_add_right (mul_lt_mul_of_pos_right hSmall (sq_pos_of_pos htt)) _
    have hClose := hNear sample hSample (hPass.trans hThreshold)
    have hz' : scaledDepth t sample.1 = z := scaledDepth_of_restored htt.ne' z
    have hzOrd : z.1 ≤ z.2 := by rw [← hz']; exact scaledDepth_feasible htt hSample.1
    have hp₂ : 0 ≤ p.2 := (active_chart_order hEq hSt hDt p).mp hzOrd
    have htEnergy : (H t sample-Q t)/t^2 < (s t)^2 :=
      (div_lt_iff₀ (sq_pos_of_pos htt)).2 (by linarith only [hPass])
    let μ := (movingGradient rho ((t,w t),x t)).2
    let B := (directionDet y.2 sample.2/t)^2
    have hEst := hClose.2
    change |(H t sample-Q t)/t^2 -
        ((movingGradient rho ((t,w t),scaledDepth t y.1)).2*
          ((scaledDepth t sample.1).2-(scaledDepth t sample.1).1)+
          5*A*((scaledDepth t sample.1).1-(scaledDepth t y.1).1)^2+
          D*((scaledDepth t sample.1).2-(scaledDepth t y.1).2)^2+G*B)| ≤
      η*(((scaledDepth t sample.1).1-(scaledDepth t y.1).1)^2+
         ((scaledDepth t sample.1).2-(scaledDepth t y.1).2)^2+B) at hEst
    rw [hz',hxEq] at hEst
    have hBudget : μ*(z.2-z.1)+η*(z.1-(x t).1)^2 < (s t)^2 := by
      have hL := (abs_le.mp hEst).1
      have hTerm₁ := mul_nonneg (show 0 ≤ 5*A-2*η by linarith only [hη₁])
        (sq_nonneg (z.1-(x t).1))
      have hTerm₂ := mul_nonneg (show 0 ≤ D-η by linarith only [hη₂,hη])
        (sq_nonneg (z.2-(x t).2))
      have hTerm₃ := mul_nonneg (sub_nonneg.mpr hη₃) (show 0 ≤ B by dsimp [B]; positivity)
      change a*d t ≤ μ at hMu
      nlinarith only [hL,htEnergy,hTerm₁,hTerm₂,hTerm₃]
    have hTangent : z.1-(x t).1 = s t*p.1 := by dsimp [z,activeDepthChart]; ring
    have hNormal : z.2-z.1 = (s t)^2/d t*p.2 := by dsimp [z,activeDepthChart]; rw [hEq]; ring
    rw [hTangent,hNormal] at hBudget
    have hNormalNonneg : 0 ≤ (s t)^2/d t*p.2 := by positivity
    have hMuNonneg : 0 ≤ μ := (mul_pos ha hDt).le.trans hMu
    have hNormalTerm := mul_nonneg hMuNonneg hNormalNonneg
    have hExp : η*(s t*p.1)^2 = (s t)^2*(η*p.1^2) := by ring
    have hU : η*p.1^2 < 1 := by
      have h := (lt_of_le_of_lt (le_add_of_nonneg_left hNormalTerm) hBudget)
      rw [hExp] at h
      exact (mul_lt_mul_iff_of_pos_left (sq_pos_of_pos hSt)).1 (by simpa only [mul_one] using h)
    have hV : a*p.2 < 1 := by
      have h := (mul_le_mul_of_nonneg_right hMu hNormalNonneg).trans_lt
        (lt_of_le_of_lt (le_add_of_nonneg_right (by positivity : 0 ≤ η*(s t*p.1)^2)) hBudget)
      have heq : a*d t*((s t)^2/d t*p.2) = (s t)^2*(a*p.2) := by
        field_simp [hDt.ne']
      rw [heq] at h
      exact (mul_lt_mul_iff_of_pos_left (sq_pos_of_pos hSt)).1 (by simpa only [mul_one] using h)
    have hUM : |p.1| < Real.sqrt (1/η) := by
      apply (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
      rw [sq_abs,Real.sq_sqrt (by positivity : 0 ≤ 1/η),lt_div_iff₀ hη]
      simpa [mul_comm η] using hU
    have hVM : |p.2| < 1/a := by
      rw [abs_of_nonneg hp₂,lt_div_iff₀ ha]
      simpa [mul_comm a] using hV
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_lt (hUM.trans_le (le_max_left _ _)) (hVM.trans_le (le_max_right _ _))
  rcases hb with ⟨h,_⟩ | ⟨h,_⟩
  · exact hClose _ h.2
  · exact hClose _ h.2

set_option maxHeartbeats 800000 in
private theorem active_slice_coefficients
    {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹))
    {w : ℝ → ℝ} (hw : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 k))
    {x : ℝ → ℝ × ℝ} (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (k,k)))
    (hX : ∀ᶠ t in 𝓝[>] (0:ℝ),
      let dir := movingJointDirection rho (capAt rho (t,w t)) (w t) (t,x t)
      (depths (t,x t),dir) ∈ cappedUnitDirections ∧
        contactHessian rho (t,w t) (depths (t,x t),dir) = contactInfimum rho (t,w t))
    (hEq : ∀ᶠ t in 𝓝[>] (0:ℝ), (x t).1 = (x t).2)
    {s d : ℝ → ℝ} (hs : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0))
    (hS : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t)
    (hD : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < d t)
    (hRatio : Tendsto (fun t => s t/d t) (𝓝[>] (0:ℝ)) (𝓝 0))
    {a : ℝ}
    (hMu : Tendsto (fun t => (movingGradient rho ((t,w t),x t)).2/d t)
      (𝓝[>] (0:ℝ)) (𝓝 (2*a))) :
    let chart (t : ℝ) := activeDepthChart (x t) (s t) (d t)
    let dir (t : ℝ) := movingJointDirection rho (capAt rho (t,w t)) (w t) (t,x t)
    let E (t : ℝ) := branchDisagreementEvent rho (w t) ((s t)^2) (dir t) t
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let G := jointSeparation rho (0,k,k)
    ∀ p : ℝ × ℝ, 0 ≤ p.2 → ∃ margin sep mix : ℝ → ℝ,
      (∀ᶠ t in 𝓝[>] (0:ℝ), Prod.mk (chart t p) ⁻¹' E t =
        quadraticSliceDisagreement (margin t) (sep t) (mix t) t) ∧
      Tendsto (fun t => margin t/(s t)^2) (𝓝[>] (0:ℝ))
        (𝓝 (1-((5*A+D)*p.1^2+2*a*p.2))) ∧
      Tendsto sep (𝓝[>] (0:ℝ)) (𝓝 G) ∧
      Tendsto (fun t => mix t/s t) (𝓝[>] (0:ℝ)) (𝓝 ((2*D*k)*p.1)) := by
  intro chart dir E A D G p hp
  obtain ⟨hRho,_,_,_,hkPos,_⟩ := moving_stationary_branch (k := k) hRoot hk
  let F := 𝓝[>] (0:ℝ)
  let z (t : ℝ) := chart t p
  let energy (t : ℝ) := normalizedReferenceExcess rho (w t) (t,x t,z t)
  let sep (t : ℝ) := rotatedSeparation rho (w t) (t,x t,z t)
  let mix (t : ℝ) := scaledRotatedMixed rho (w t) (t,x t,z t)
  let μ (t : ℝ) := (movingGradient rho ((t,w t),x t)).2
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have hPath := ht.prodMk_nhds hw
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hz : Tendsto z F (𝓝 (k,k)) := active_depth_chart_tends_to hx hs hRatio p
  have hOrd : ∀ᶠ t in F, (z t).1 ≤ (z t).2 := by
    filter_upwards [hEq,hS,hD] with t he hs hd
    exact (active_chart_order he hs hd p).mpr hp
  refine ⟨fun t => (s t)^2-energy t,sep,mix,?_,?_,?_,?_⟩
  · have hXGeo := (ht.prodMk_nhds (hw.prodMk_nhds hx)).eventually (variable_depth_geometry hRho hkPos)
    have hZGeo := (ht.prodMk_nhds (hw.prodMk_nhds hz)).eventually (variable_depth_geometry hRho hkPos)
    filter_upwards [hX,hOrd,hPos,hPath.eventually (capAt_admissible hRho),hXGeo,hZGeo]
      with t hXt hOrd ht hCap hxg hzg
    have hzFeas := depthTriangle_of_scaled ht hzg.1 hOrd hzg.2.1
    have h := raw_slice_matches_quadratic (ε := (s t)^2) hRho hRoot ht hCap.1 hCap.2
      hxg.1 hzg.1 hXt.1.1 hzFeas hxg.2.2 hzg.2.2
    dsimp only at h
    rw [hXt.2] at h
    exact h
  · apply active_even_margin_limit (μ := μ) hS hD hRatio hMu
    intro η hη
    obtain ⟨R,hR,hEst⟩ := variable_even_excess_estimate hRoot hk hx hw hX η hη
    filter_upwards [hEst,hEq,hOrd,hz.eventually (Metric.ball_mem_nhds (k,k) hR)] with
      t hEst he hOrd hZ
    have hh := hEst (z t) hZ hOrd
    dsimp only at hh
    have hTangent : (z t).1-(x t).1 = s t*p.1 := by dsimp [z,chart,activeDepthChart]; ring
    have hNormal : (z t).2-(z t).1 = (s t)^2/d t*p.2 := by
      dsimp [z,chart,activeDepthChart]
      rw [he]
      ring
    have hSecond : (z t).2-(x t).2 = s t*p.1+(s t)^2/d t*p.2 := by
      dsimp [z,chart,activeDepthChart]
      ring
    rw [hTangent,hNormal,hSecond] at hh
    simpa only [add_assoc,add_comm,add_left_comm] using hh
  · obtain ⟨hCont,hVal⟩ := cap_rotation_separation_limit hRho hkPos
    change Tendsto sep F (𝓝 (jointSeparation rho (0,k,k)))
    have hArgs : Tendsto (fun t => (t,w t,x t,z t)) F (𝓝 ((0,k,(k,k),(k,k)) : CapRotation)) :=
      ht.prodMk_nhds (hw.prodMk_nhds (hx.prodMk_nhds hz))
    have hLimit := hCont.tendsto.comp hArgs
    rw [hVal] at hLimit
    simpa only [Function.comp_def,capRotationSeparation,Prod.fst,Prod.snd,sep] using hLimit
  · exact active_chart_mix_limit hRoot hRho hkPos hx hw hs hS hRatio p

private theorem active_chart_map {s d : ℝ} (hs : 0 < s) (hd : 0 < d) (x : ℝ × ℝ) :
    (volume : Measure (ℝ × ℝ)).map (activeDepthChart x s d) =
      ENNReal.ofReal (d/s^3) • volume := by
  let V : Measure ℝ := volume
  let W : Measure (ℝ × ℝ) := volume
  let stretch (p : ℝ × ℝ) := (s*p.1,(s^2/d)*p.2)
  let shear (p : ℝ × ℝ) := (p.1,p.1+p.2)
  let translate (p : ℝ × ℝ) := x+p
  let c := ENNReal.ofReal (d/s^3)
  have hb : 0 < s^2/d := by positivity
  have hS : Measurable (fun p : ℝ => s*p) := by fun_prop
  have hD : Measurable (fun p : ℝ => s^2/d*p) := by fun_prop
  have hStretch : Measurable stretch := hS.prodMap hD
  have hShear : MeasurePreserving shear W W := measurePreserving_prod_add V V
  have hTranslate : MeasurePreserving translate W W := measurePreserving_add_left W x
  have hProd : W.map stretch = c • W := by
    change (V.prod V).map (Prod.map (fun p : ℝ => s*p) (fun p : ℝ => s^2/d*p)) =
      c • (V.prod V)
    rw [← Measure.map_prod_map _ _ hS hD]
    simp only [V,Real.map_volume_mul_left hs.ne',Real.map_volume_mul_left hb.ne',
      abs_of_pos (inv_pos.mpr hs),abs_of_pos (inv_pos.mpr hb),Measure.prod_smul_left,
      Measure.prod_smul_right,smul_smul]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hb.le)]
    congr 2
    field_simp [hs.ne',hd.ne']
  have hChart : activeDepthChart x s d = translate ∘ shear ∘ stretch := by
    funext p
    apply Prod.ext <;> dsimp [activeDepthChart,translate,shear,stretch] <;> ring
  rw [hChart,← Measure.map_map hTranslate.measurable (hShear.measurable.comp hStretch),
    ← Measure.map_map hShear.measurable hStretch,hProd]
  rw [Measure.map_smul _ hShear.measurable.aemeasurable,hShear.map_eq,
    Measure.map_smul _ hTranslate.measurable.aemeasurable,hTranslate.map_eq]

private theorem active_volume_eq_integral
    {E : Set ((ℝ × ℝ) × ℝ)} (hE : MeasurableSet E)
    (hFinite : ∀ᵐ z : ℝ × ℝ ∂volume, (volume : Measure ℝ) (Prod.mk z ⁻¹' E) < ⊤)
    {t s d : ℝ} (ht : 0 < t) (hs : 0 < s) (hd : 0 < d) (x : ℝ × ℝ) :
    d*(volume E).toReal/(t*s^4) = ∫ p : ℝ × ℝ,
      ((volume : Measure ℝ) (Prod.mk (activeDepthChart x s d p) ⁻¹' E)).toReal/(t*s) := by
  let S (z : ℝ × ℝ) := (volume : Measure ℝ) (Prod.mk z ⁻¹' E)
  let f (z : ℝ × ℝ) := (S z).toReal
  let chart := activeDepthChart x s d
  have hS : Measurable S := measurable_measure_prodMk_left hE
  have hChart : Measurable chart := by unfold chart activeDepthChart; fun_prop
  have hVol : (volume : Measure ((ℝ × ℝ) × ℝ)) E = ∫⁻ z, S z := Measure.prod_apply hE
  have hReal : (∫ z, f z ∂(volume : Measure (ℝ × ℝ))) = (∫⁻ z, S z).toReal :=
    integral_toReal (μ := volume) hS.aemeasurable hFinite
  have hMap := integral_map_of_stronglyMeasurable (μ := volume) hChart hS.ennreal_toReal.stronglyMeasurable
  change (∫ z, f z ∂(volume : Measure (ℝ × ℝ)).map chart) = (∫ p, f (chart p)) at hMap
  rw [active_chart_map hs hd,integral_smul_measure,ENNReal.toReal_ofReal (by positivity)] at hMap
  change d*(volume E).toReal/(t*s^4) = ∫ p, f (chart p)/(t*s)
  rw [integral_div, hVol, ← hReal, ← hMap]
  simp only [smul_eq_mul]
  field_simp [ht.ne',hs.ne']

private theorem active_slices_bounded
    {rho k R : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k) (hR : 0 < R)
    {w : ℝ → ℝ} (hw : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 k))
    {x : ℝ → ℝ × ℝ} (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (k,k)))
    (hX : ∀ᶠ t in 𝓝[>] (0:ℝ),
      let dir := movingJointDirection rho (capAt rho (t,w t)) (w t) (t,x t)
      (depths (t,x t),dir) ∈ cappedUnitDirections ∧
        contactHessian rho (t,w t) (depths (t,x t),dir) = contactInfimum rho (t,w t))
    {s d : ℝ → ℝ} (hs : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0))
    (hS : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t)
    (hRatio : Tendsto (fun t => s t/d t) (𝓝[>] (0:ℝ)) (𝓝 0))
    {G : ℝ} (hG : 0 < G) (hGdef : G = jointSeparation rho (0,k,k)) :
    let chart (t : ℝ) := activeDepthChart (x t) (s t) (d t)
    let dir (t : ℝ) := movingJointDirection rho (capAt rho (t,w t)) (w t) (t,x t)
    let E (t : ℝ) := branchDisagreementEvent rho (w t) ((s t)^2) (dir t) t
    (∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p b, (chart t p,b) ∈ E t → ‖p‖ < R) →
    ∃ C ≥ 0, ∀ᶠ t in 𝓝[>] (0:ℝ), MeasurableSet (E t) ∧
      ∀ p : ℝ × ℝ, let S := (volume : Measure ℝ) (Prod.mk (chart t p) ⁻¹' E t)
        S < ⊤ ∧ ‖S.toReal/(t*s t)‖ ≤ (Metric.ball 0 R).indicator (fun _ => C) p := by
  intro chart dir E hSupport
  let K := 2*radialCoefficient rho rho 1*k
  let B := (1+|K|)*(2*R)
  let C := 16*B/G
  have hC : 0 ≤ C := by dsimp [C,B]; positivity
  refine ⟨C,hC,?_⟩
  let F := 𝓝[>] (0:ℝ)
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hPath := ht.prodMk_nhds hw
  obtain ⟨hSep,hG0⟩ := cap_rotation_separation_limit hRho hk
  have hNearSep := hSep.eventually (Ioi_mem_nhds (show G/2 <
      capRotationSeparation rho (0,k,(k,k),(k,k)) by rw [hG0,← hGdef]; exact half_lt_self hG))
  obtain ⟨R₀,hR₀,hSepBox⟩ := Metric.eventually_nhds_iff_ball.mp hNearSep
  obtain ⟨R₁,hR₁,hGeoBox⟩ := Metric.eventually_nhds_iff_ball.mp (variable_depth_geometry hRho hk)
  let δ := min R₀ R₁
  have hδ : 0 < δ := lt_min hR₀ hR₁
  have hRatioBound : ∀ᶠ t in F, |s t/d t| < 1 := by
    exact hRatio.abs.eventually (Iio_mem_nhds (by norm_num : |(0:ℝ)| < 1))
  filter_upwards [hPos,hS,hX,hSupport,hRatioBound,hPath.eventually (capAt_admissible hRho),
    hw.eventually (Metric.ball_mem_nhds k hδ),
    uniform_centered_depth_neighborhood hx hs (show 0 ≤ 2*R by positivity) hδ,
    variable_centered_mix_error hRoot hRho hk (show 0 ≤ 2*R by positivity) hx hw hs hS zero_lt_one] with
    t ht hs hX hSupport hRatio hCap hW hBall hMix
  let gate := contactSamples (contactHessian rho (t,w t)) (dir t) (contactInfimum rho (t,w t)+(s t)^2*t^2)
  have hGate : MeasurableSet gate := contactSamples_measurable rho _ (t,w t) (dir t)
    ⟨hCap.1.1.le,hCap.1.2.le⟩
  have hPlus := measure_branch_gate t
    (show Measurable fun b : ℝ => Real.arcsin (t*b) by fun_prop) hGate
  have hMinus := measure_branch_gate t
    (show Measurable fun b : ℝ => Real.pi-Real.arcsin (t*b) by fun_prop) hGate
  refine ⟨(hPlus.diff hMinus).union (hMinus.diff hPlus),?_⟩
  intro p S
  let z := chart t p
  let U := Metric.ball (0:ℝ × ℝ) R
  by_cases hp : p ∈ U
  · rw [indicator_of_mem hp]
    by_cases hOrd : z.1 ≤ z.2
    · let q : ℝ × ℝ := (p.1,p.1+s t/d t*p.2)
      have hq : ‖q‖ ≤ 2*R := by
        have hp' : ‖p‖ ≤ R := by simpa [U] using (Metric.mem_ball.mp hp).le
        have h₁ : |p.1| ≤ R := (norm_fst_le p).trans hp'
        have h₂ : |p.2| ≤ R := (norm_snd_le p).trans hp'
        rw [Prod.norm_def, max_le_iff]
        change |p.1| ≤ 2*R ∧ |p.1+s t/d t*p.2| ≤ 2*R
        refine ⟨h₁.trans (by linarith only [hR]),?_⟩
        have h := (abs_add_le p.1 (s t/d t*p.2)).trans
          (add_le_add h₁ ((abs_mul _ _).le.trans
            ((mul_le_of_le_one_left (abs_nonneg _) hRatio.le).trans h₂)))
        exact h.trans_eq (by ring)
      obtain ⟨hRef,hSample⟩ := hBall q hq
      have hz : z = s t • q+x t := active_depth_eq_shift _ _ _ _
      have hLift (y : ℝ × ℝ) (h : (t,x t,y) ∈ Metric.ball ((0,(k,k),(k,k)) : MixedParam) δ) :
          (t,w t,x t,y) ∈ Metric.ball ((0,k,(k,k),(k,k)) : CapRotation) δ := by
        rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at h
        rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq]
        exact max_lt h.1 (max_lt (Metric.mem_ball.mp hW) h.2)
      have hChartBall := hLift z (hz.symm ▸ hSample)
      have hZGeo (y : ℝ × ℝ) (hy : (t,w t,x t,y) ∈ Metric.ball ((0,k,(k,k),(k,k)) : CapRotation) δ) :
          0 < y.1 ∧ t*(y.1+y.2) < 1 ∧ 0 < capSep rho (t,w t,y) := by
        rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff,max_lt_iff] at hy
        apply hGeoBox (t,w t,y)
        rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq]
        exact (max_lt hy.1 (max_lt hy.2.1 hy.2.2.2)).trans_le (min_le_right _ _)
      have hxg := hZGeo (x t) (hLift _ hRef)
      have hzg := hZGeo z hChartBall
      have hzFeas := depthTriangle_of_scaled ht hzg.1 hOrd hzg.2.1
      have hFormula := raw_slice_matches_quadratic (ε := (s t)^2) hRho hRoot ht
        hCap.1 hCap.2 hxg.1 hzg.1 hX.1.1 hzFeas hxg.2.2 hzg.2.2
      dsimp only at hFormula
      rw [hX.2] at hFormula
      change Prod.mk z ⁻¹' E t = _ at hFormula
      have hSepBound := hSepBox _ (Metric.ball_subset_ball (min_le_left _ _) hChartBall)
      have hMixed := hMix q hq
      rw [← hz] at hMixed
      have hMBound : |scaledRotatedMixed rho (w t) (t,x t,z)| ≤ B*s t := by
        have hKey : |scaledRotatedMixed rho (w t) (t,x t,z)/s t| ≤ B := by
          have h := abs_add_le (scaledRotatedMixed rho (w t) (t,x t,z)/s t-K*q.2) (K*q.2)
          rw [sub_add_cancel] at h
          refine h.trans ?_
          rw [abs_mul]
          have hq₂ : |q.2| ≤ ‖q‖ := norm_snd_le q
          have hMixed' : |scaledRotatedMixed rho (w t) (t,x t,z)/s t-K*q.2| ≤ ‖q‖ := by
            simpa only [K,one_mul] using hMixed
          have h := add_le_add hMixed' (mul_le_mul_of_nonneg_left hq₂ (abs_nonneg K))
          exact h.trans (by
            dsimp [B]
            rw [add_mul,one_mul]
            exact add_le_add hq (mul_le_mul_of_nonneg_left hq (abs_nonneg _)))
        rw [abs_div,abs_of_pos hs] at hKey
        exact (div_le_iff₀ hs).mp hKey
      change ((volume : Measure ℝ) (Prod.mk z ⁻¹' E t)) < ⊤ ∧
        ‖((volume : Measure ℝ) (Prod.mk z ⁻¹' E t)).toReal/(t*s t)‖ ≤ C
      rw [hFormula]
      obtain ⟨hFin,hBound⟩ := normalized_slice_uniform_bound ht hs hG hSepBound.le hMBound
      refine ⟨hFin,?_⟩
      rwa [Real.norm_eq_abs,abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg (mul_nonneg ht.le hs.le))]
    · have hEmpty := infeasible_depth_slice_empty (rho := rho) (k := w t) (d := dir t)
        (ε := (s t)^2) (z := z) ht (fun h => hOrd h.2)
      change Prod.mk z ⁻¹' E t = ∅ at hEmpty
      simp [S,z,hEmpty,hC]
  · rw [indicator_of_notMem hp]
    have hEmpty : Prod.mk z ⁻¹' E t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      exact hp (Metric.mem_ball.mpr (by simpa only [dist_zero_right] using hSupport p b hb))
    simp [S,z,hEmpty]

set_option maxHeartbeats 1000000 in
private theorem active_integral_at_chosen_reference
    {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹))
    {w : ℝ → ℝ} (hw : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 k))
    {x : ℝ → ℝ × ℝ} (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (k,k)))
    (hX : ∀ᶠ t in 𝓝[>] (0:ℝ),
      let dir := movingJointDirection rho (capAt rho (t,w t)) (w t) (t,x t)
      (depths (t,x t),dir) ∈ cappedUnitDirections ∧
        contactHessian rho (t,w t) (depths (t,x t),dir) = contactInfimum rho (t,w t))
    (hEq : ∀ᶠ t in 𝓝[>] (0:ℝ), (x t).1 = (x t).2)
    {s d : ℝ → ℝ} (hs : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0))
    (hS : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t)
    (hD : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < d t)
    (hRatio : Tendsto (fun t => s t/d t) (𝓝[>] (0:ℝ)) (𝓝 0))
    {a : ℝ} (ha : 0 < a)
    (hMu : Tendsto (fun t => (movingGradient rho ((t,w t),x t)).2/d t)
      (𝓝[>] (0:ℝ)) (𝓝 (2*a))) :
    let dir (t : ℝ) := movingJointDirection rho (capAt rho (t,w t)) (w t) (t,x t)
    let E (t : ℝ) := branchDisagreementEvent rho (w t) ((s t)^2) (dir t) t
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let G := jointSeparation rho (0,k,k)
    Tendsto (fun t => d t * (volume (E t)).toReal/(t*(s t)^4)) (𝓝[>] (0:ℝ))
      (𝓝 (∫ p : ℝ × ℝ, if 0 ≤ p.2 ∧ (5*A+D)*p.1^2+2*a*p.2<1
        then (4*(2*D*k))/G*|p.1| else 0)) := by
  intro dir E A D G
  let F := 𝓝[>] (0:ℝ)
  let chart (t : ℝ) := activeDepthChart (x t) (s t) (d t)
  let K := 2*D*k
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  obtain ⟨hRho,_,_,hDpos,hkPos,_⟩ := moving_stationary_branch (k := k) hRoot hk
  have hG : 0 < G := by
    obtain ⟨_,_,hP,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hkPos.ne'
    simpa [G,movingCap] using hP
  have hK : 0 ≤ K := by
    change 0 < D at hDpos
    dsimp only [K]
    positivity
  have hMuLower : ∀ᶠ t in F, a*d t ≤ (movingGradient rho ((t,w t),x t)).2 := by
    filter_upwards [hD,hMu.eventually (Ioi_mem_nhds (by linarith only [ha] : a < 2*a))]
      with t hd h
    exact ((lt_div_iff₀ hd).mp h).le
  obtain ⟨R,hR,hSupport⟩ := active_scaled_support hRoot hk hw hX hEq hs hS hD ha hMuLower
  obtain ⟨C,_,hBound⟩ := active_slices_bounded hRoot hRho hkPos hR hw hx hX hs hS hRatio hG rfl hSupport
  have hMeas : ∀ᶠ t in F, MeasurableSet (E t) ∧ Measurable (chart t) :=
    hBound.mono fun t ht => ⟨ht.1,by unfold chart activeDepthChart; fun_prop⟩
  refine active_gate_volume_limit (H := 5*A) (D := D) (K := K)
    (C := C) (V := Metric.ball (0:ℝ × ℝ) R) ha hG hK
    Metric.isOpen_ball.measurableSet measure_ball_ne_top hMeas ?_ ?_ ?_ ?_ hs hS
  · exact hBound.mono fun _ ht p => (ht.2 p).2
  · filter_upwards [hBound,hPos,hS,hD] with t hB ht hs hd
    apply active_volume_eq_integral hB.1 _ ht hs hd
    apply Eventually.of_forall
    intro z
    let p : ℝ × ℝ := ((z.1-(x t).1)/s t,
      (z.2-(x t).2-(z.1-(x t).1))*d t/(s t)^2)
    have he : chart t p = z := by
      apply Prod.ext <;> dsimp [chart,activeDepthChart,p] <;>
        field_simp [hs.ne',hd.ne'] <;> ring
    have hFin := (hB.2 p).1
    change (volume : Measure ℝ) (Prod.mk (chart t p) ⁻¹' E t) < ⊤ at hFin
    rwa [he] at hFin
  · intro p hp
    filter_upwards [hPos,hEq,hS,hD] with t ht he hs hd
    exact infeasible_depth_slice_empty ht
      (fun h => hp.not_ge ((active_chart_order he hs hd p).mp h.2))
  · exact active_slice_coefficients hRoot hk hw hx hX hEq hs hS hD hRatio hMu

private theorem active_weighted_area {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    (∫ p : ℝ × ℝ, if 0 ≤ p.2 ∧ c*p.1^2+2*a*p.2 < 1 then |p.1| else 0) =
      1/(4*a*c) := by
  let R := √(1/c)
  let B := 1/(2*a)
  let region : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ c*p.1^2+2*a*p.2 < 1}
  let box : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 B
  let f (p : ℝ × ℝ) := region.indicator (fun p => |p.1|) p
  have hR : 0 < R := Real.sqrt_pos.2 (one_div_pos.2 hc)
  have hR2 : R^2 = 1/c := Real.sq_sqrt (by positivity)
  have hB : 0 < B := by dsimp [B]; positivity
  have h2a : 0 < 2*a := by positivity
  have hReg : MeasurableSet region := by
    have hEnergy : Measurable (fun p : ℝ × ℝ => c*p.1^2+2*a*p.2) := by fun_prop
    exact (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt hEnergy measurable_const)
  have hBox : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
  have hFin : (volume : Measure (ℝ × ℝ)) box ≠ ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hSmall : region ⊆ box := by
    rintro p ⟨hp,hEnergy⟩
    have h0 : c*p.1^2 < 1 := by
      have h := mul_nonneg h2a.le hp
      linarith only [hEnergy,h]
    have h1 : |p.1| < R := by
      apply (sq_lt_sq₀ (abs_nonneg _) hR.le).1
      rw [sq_abs,hR2,lt_div_iff₀ hc]
      simpa [mul_comm c] using h0
    have h2 : p.2 < B := by
      apply (lt_div_iff₀ h2a).2
      have h := mul_nonneg hc.le (sq_nonneg p.1)
      nlinarith only [hEnergy,h]
    exact ⟨⟨(abs_lt.mp h1).1.le,(abs_lt.mp h1).2.le⟩,hp,h2.le⟩
  have hf : Integrable f (volume : Measure (ℝ × ℝ)) := by
    have hI : Integrable (box.indicator (fun _ => R)) (volume : Measure (ℝ × ℝ)) :=
      (integrableOn_const hFin).integrable_indicator hBox
    refine hI.mono' ((measurable_fst.abs.indicator hReg).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun p => by
      by_cases hp : p ∈ region
      · rw [show f p = |p.1| from indicator_of_mem hp _, indicator_of_mem (hSmall hp)]
        rw [Real.norm_eq_abs,abs_abs,abs_le]
        exact (hSmall hp).1
      · rw [show f p = 0 from indicator_of_notMem hp _, norm_zero]
        by_cases h : p ∈ box
        · rw [indicator_of_mem h]
          exact hR.le
        · rw [indicator_of_notMem h]
  let poly (u : ℝ) := |u| * ((1-c*u^2)/(2*a))
  have hSlice (u : ℝ) : (∫ v : ℝ, f (u,v)) = (Icc (-R) R).indicator poly u := by
    let height := (1-c*u^2)/(2*a)
    have hF : (fun v : ℝ => f (u,v)) = (Ico 0 height).indicator (fun _ => |u|) := by
      funext v
      have hSet : (u,v) ∈ region ↔ v ∈ Ico 0 height := by
        change 0 ≤ v ∧ c*u^2+2*a*v < 1 ↔ 0 ≤ v ∧ v < (1-c*u^2)/(2*a)
        rw [lt_div_iff₀ h2a]
        constructor <;> rintro ⟨hv,h⟩ <;> exact ⟨hv, by linarith only [h]⟩
      simp only [f,Set.indicator_apply,hSet]
    rw [hF,integral_indicator_const _ measurableSet_Ico,Measure.real_def,Real.volume_Ico,sub_zero,smul_eq_mul]
    by_cases hu : u ∈ Icc (-R) R
    · rw [indicator_of_mem hu]
      have hAbs : |u| ≤ R := abs_le.mpr hu
      have hu2 : u^2 ≤ R^2 := by
        rw [← sq_abs u]
        exact (sq_le_sq₀ (abs_nonneg _) hR.le).2 hAbs
      have hMul := mul_le_mul_of_nonneg_left hu2 hc.le
      rw [hR2, mul_one_div_cancel hc.ne'] at hMul
      have hH : 0 ≤ height := div_nonneg (sub_nonneg.mpr hMul) h2a.le
      rw [ENNReal.toReal_ofReal hH]
      exact mul_comm _ _
    · rw [indicator_of_notMem hu]
      have hAbs : R < |u| := lt_of_not_ge (fun h => hu (abs_le.mp h))
      have hu2 : R^2 < u^2 := by
        rw [← sq_abs u]
        exact (sq_lt_sq₀ hR.le (abs_nonneg _)).2 hAbs
      have hMul := mul_lt_mul_of_pos_left hu2 hc
      rw [hR2, mul_one_div_cancel hc.ne'] at hMul
      have hH : height ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hMul.le) h2a.le
      simp [ENNReal.ofReal_eq_zero.mpr hH]
  have hFun : (fun p : ℝ × ℝ => if 0 ≤ p.2 ∧ c*p.1^2+2*a*p.2 < 1 then |p.1| else 0) = f := by
    funext p
    simp only [f,Set.indicator_apply,region,mem_ofPred_eq]
  rw [hFun]
  change (∫ p, f p ∂(volume : Measure ℝ).prod volume) = _
  rw [integral_prod f hf]
  simp_rw [hSlice]
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith only [hR] : -R ≤ R)]
  have hPoly : Continuous poly := by unfold poly; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hPoly.intervalIntegrable (-R) 0) (hPoly.intervalIntegrable 0 R)]
  have hEven : (∫ u in -R..0, poly u) = ∫ u in 0..R, poly u := by
    calc
      _ = ∫ u in 0..R, poly (-u) := by
        simpa only [neg_zero] using (intervalIntegral.integral_comp_neg (f := poly) (a := 0) (b := R)).symm
      _ = _ := by simp only [poly,abs_neg,neg_sq]
  rw [hEven]
  have hPolyEq : (∫ u in 0..R, poly u) =
      ∫ u in 0..R, (1/(2*a))*(u-c*u^3) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hR.le] at hu
    have hu0 : 0 ≤ u := hu.1
    dsimp [poly]
    rw [abs_of_nonneg hu0]
    ring
  have hLinear : IntervalIntegrable (fun u : ℝ => u) volume 0 R :=
    continuous_id.intervalIntegrable _ _
  have hCubic : IntervalIntegrable (fun u : ℝ => c*u^3) volume 0 R :=
    (by fun_prop : Continuous (fun u : ℝ => c*u^3)).intervalIntegrable _ _
  rw [hPolyEq,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hLinear hCubic,
    intervalIntegral.integral_const_mul,integral_id,integral_pow]
  have hR4 : R^4 = (1/c)^2 := by rw [show R^4 = (R^2)^2 by ring,hR2]
  norm_num only [zero_pow,OfNat.ofNat_ne_zero,sub_zero,Nat.reduceAdd]
  rw [hR2,hR4]
  field_simp [hc.ne',ha.ne']
  <;> ring

set_option maxHeartbeats 1000000 in
/-- Below contact, a setback large relative to the square root of the excess produces
a thinner normal scale and a limit independent of the attaining reference. -/
theorem strongly_active_branch_limit
    {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) :
    let H := 5*anchorScaleCoefficient rho 1
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    let F := 𝓝[>] (0:ℝ)
    ∃ W : ℝ → ℝ, W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      (∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, contactHessian rho p y = contactInfimum rho p ∧
          ∀ z ∈ cappedUnitDirections, contactHessian rho p z = contactInfimum rho p →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      ∀ {w s : ℝ → ℝ}, Tendsto w F (𝓝 k) → Tendsto s F (𝓝 0) →
        (∀ᶠ t in F, 0 < s t) →
        let d (t : ℝ) := W t-w t
        Tendsto (fun t => d t/s t) F atTop →
        ∀ {y : ℝ → (ℝ × ℝ) × (ℝ × ℝ)},
          (∀ᶠ t in F, y t ∈ cappedUnitDirections ∧
            contactHessian rho (t,w t) (y t) = contactInfimum rho (t,w t)) →
          Tendsto (fun t => d t*(volume (branchDisagreementEvent rho (w t) ((s t)^2)
            (y t).2 t)).toReal/(t*(s t)^4)) F (𝓝 (2*k/(G*H))) := by
  intro H k G F
  let D := radialCoefficient rho rho 1
  let a := H*D/(H+D)
  obtain ⟨hRho,hA,_,hD,hk,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  have hH : 0 < H := by dsimp [H]; positivity
  change 0 < D at hD
  have hG : 0 < G := by
    obtain ⟨_,_,hP,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hP
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨W,S,hS,hW0,hWD,hContact,hMul⟩ := moving_cap_contact_multiplier hRoot
  refine ⟨W,hW0,hWD,hContact,?_⟩
  intro w s hw hs hS d hRate y hy
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have hPath := ht.prodMk_nhds hw
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hDpos : ∀ᶠ t in F, 0 < d t := by
    filter_upwards [hS,hRate.eventually_gt_atTop 0] with t hst hrate
    exact (div_pos_iff_of_pos_right hst).mp hrate
  have hRatio : Tendsto (fun t => s t/d t) F (𝓝 0) := by
    simpa only [Function.comp_def,inv_div] using tendsto_inv_atTop_zero.comp hRate
  obtain ⟨x,hx,hX⟩ := variable_chosen_contact_reference (k := k) hRoot rfl hw
  let dir (t : ℝ) := movingJointDirection rho (capAt rho (t,w t)) (w t) (t,x t)
  have hxEq : ∀ᶠ t in F, (x t).1 = (x t).2 := by
    filter_upwards [hX,hPos,hDpos,hPath.eventually hContact] with t hX ht hd hContact
    obtain ⟨b,hb,hbQ,hChar⟩ := hContact ht
    have hAct := (hChar _ hX.1 hX.2).2.mpr (sub_nonneg.mp hd.le)
    have h : 1-t*(x t).2+t*(x t).1 = 1 := hAct
    have hZero : t*((x t).1-(x t).2) = 0 := by linarith only [h]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left ht.ne')
  have hMu : Tendsto (fun t => (movingGradient rho ((t,w t),x t)).2/d t) F (𝓝 (2*a)) := by
    apply Metric.tendsto_nhds.2
    intro δ hδ
    have hη : 0 < δ/2 := half_pos hδ
    filter_upwards [hX,hPos,hDpos,hPath.eventually (hMul (δ/2) hη)] with t hX ht hd hMul
    have hx' : scaledDepth t (depths (t,x t)) = x t := by
      apply Prod.ext <;> dsimp [depths,scaledDepth] <;> field_simp [ht.ne'] <;> ring
    have h := (hMul ht (depths (t,x t),dir t) hX.1 hX.2).2.2.2.1
    change |(movingGradient rho ((t,w t),scaledDepth t (depths (t,x t)))).2 -
      (2*H*D/(H+D))*max 0 (d t)| ≤ (δ/2)*max 0 (d t) at h
    rw [hx',max_eq_right hd.le] at h
    have hCoef : 2*H*D/(H+D) = 2*a := by dsimp [a]; ring
    rw [hCoef] at h
    rw [Real.dist_eq,show (movingGradient rho ((t,w t),x t)).2/d t-2*a =
      ((movingGradient rho ((t,w t),x t)).2-(2*a)*d t)/d t by field_simp [hd.ne']]
    rw [abs_div,abs_of_pos hd,div_lt_iff₀ hd]
    exact h.trans_lt (mul_lt_mul_of_pos_right (by linarith only [hδ] : δ/2 < δ) hd)
  have hIntegral := active_integral_at_chosen_reference hRoot (k := k) rfl hw hx hX hxEq
    hs hS hDpos hRatio ha hMu
  have hArea := active_weighted_area (add_pos hH hD) ha
  have hMass :
      (∫ p : ℝ × ℝ, if 0 ≤ p.2 ∧ (H+D)*p.1^2+2*a*p.2 < 1
        then 4*(2*D*k)/G*|p.1| else 0) = 2*k/(G*H) := by
    have hFun : (fun p : ℝ × ℝ => if 0 ≤ p.2 ∧ (H+D)*p.1^2+2*a*p.2 < 1
        then 4*(2*D*k)/G*|p.1| else 0) =
      fun p => (4*(2*D*k)/G)*(if 0 ≤ p.2 ∧ (H+D)*p.1^2+2*a*p.2 < 1 then |p.1| else 0) := by
      funext p
      split_ifs <;> simp
    rw [hFun,integral_const_mul,hArea]
    dsimp [a]
    field_simp [hG.ne',hH.ne',hD.ne',(add_pos hH hD).ne']
  change Tendsto _ F
    (𝓝 (∫ p : ℝ × ℝ, if 0 ≤ p.2 ∧ (H+D)*p.1^2+2*a*p.2 < 1
      then 4*(2*D*k)/G*|p.1| else 0)) at hIntegral
  rw [hMass] at hIntegral
  apply hIntegral.congr'
  filter_upwards [hPos,hX,hy,hPath.eventually (moving_cap_contact_observation_independent hRoot)]
    with t ht hX hy hInv
  obtain ⟨_,hAxis,_⟩ := hInv ht (depths (t,x t),dir t) hX.1 hX.2 (y t) hy.1 hy.2
  have hEvent : branchDisagreementEvent rho (w t) ((s t)^2) (dir t) t =
      branchDisagreementEvent rho (w t) ((s t)^2) (y t).2 t := by
    rcases hAxis with h | h
    · rw [h]
    · rw [h]
      have hGate := contactSamples_neg (normalizeCost 1 0 (t^5) (capAt rho (t,w t)))
        (dir t) (contactInfimum rho (t,w t)+(s t)^2*t^2)
      change contactSamples (contactHessian rho (t,w t)) (-dir t) _ =
        contactSamples (contactHessian rho (t,w t)) (dir t) _ at hGate
      unfold branchDisagreementEvent
      dsimp only
      rw [hGate]
  rw [hEvent]

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchActiveLimit
