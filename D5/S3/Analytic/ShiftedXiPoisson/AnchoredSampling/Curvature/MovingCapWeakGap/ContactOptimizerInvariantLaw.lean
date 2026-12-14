/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactOptimizerInvariantLaw
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactOptimizerInvariantLaw
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The conditional signed Hessian law is independent of the attaining optimizer. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactOffsetJointDistribution
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactOptimizerInvariantLaw

open Set Filter Topology MeasureTheory
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open WeightedCappedLimit
open MovingCapWeakGap.ContactSublevelVolume

noncomputable section

private theorem lineHessian_neg (f : (ℝ × ℝ) → ℝ) (z d : ℝ × ℝ) :
    lineHessian f z (-d) = lineHessian f z d := by
  let g (r : ℝ) := f (r • d + z)
  have h (r : ℝ) : f (r • (-d) + z) = g (-r) := by
    dsimp [g]
    rw [smul_neg, neg_smul]
  change iteratedDeriv 2 (fun r : ℝ => f (r • (-d) + z)) 0 = iteratedDeriv 2 g 0
  rw [funext h]
  simpa using iteratedDeriv_comp_neg 2 g (0 : ℝ)

private theorem angleDirection_neg (d : ℝ × ℝ) (θ : ℝ) :
    angleDirection (-d) θ = -angleDirection d θ := by
  ext <;> simp [angleDirection] <;> ring

private theorem contactSamples_neg (f : (ℝ × ℝ) → ℝ) (d : ℝ × ℝ) (a : ℝ) :
    contactSamples (fun y => lineHessian f y.1 y.2) (-d) a =
      contactSamples (fun y => lineHessian f y.1 y.2) d a := by
  ext x
  simp only [contactSamples, mem_ofPred_eq, angleDirection_neg, lineHessian_neg]

private theorem signed_angle_neg (d : ℝ × ℝ) (θ : ℝ) :
    (-d).1*(angleDirection (-d) θ).2-(-d).2*(angleDirection (-d) θ).1 =
      d.1*(angleDirection d θ).2-d.2*(angleDirection d θ).1 := by
  rw [angleDirection_neg]
  simp

private theorem antipodal_of_det_zero {d e : ℝ × ℝ}
    (hd : euclideanSquare d = 1) (he : euclideanSquare e = 1)
    (hdet : d.1*e.2-d.2*e.1 = 0) : e = d ∨ e = -d := by
  unfold euclideanSquare at hd he
  let dot := d.1*e.1+d.2*e.2
  have hIdentity : dot^2+(d.1*e.2-d.2*e.1)^2 = (d.1^2+d.2^2)*(e.1^2+e.2^2) := by
    unfold dot
    ring
  rw [hd, he, hdet] at hIdentity
  have hDot : dot^2 = 1 := by linarith
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp (show dot^2=(1:ℝ)^2 by norm_num [hDot])) with h | h
  · left
    have hSum : (e.1-d.1)^2+(e.2-d.2)^2 = 0 := by
      dsimp [dot] at h
      linear_combination hd + he - 2*h
    apply Prod.ext
    · nlinarith [sq_nonneg (e.2-d.2)]
    · nlinarith [sq_nonneg (e.1-d.1)]
  · right
    have hSum : (e.1+d.1)^2+(e.2+d.2)^2 = 0 := by
      dsimp [dot] at h
      linear_combination hd + he + 2*h
    apply Prod.ext
    · change e.1 = -d.1
      nlinarith [sq_nonneg (e.2+d.2)]
    · change e.2 = -d.2
      nlinarith [sq_nonneg (e.1+d.1)]

open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactJointDirection MovingCapWeakGap.ContactMultiplier
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition

set_option maxHeartbeats 1200000 in
private theorem attaining_optimizer_axis {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) :
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H := contactHessian rho
    let Q := contactInfimum rho
    ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
      ∀ y ∈ cappedUnitDirections, H p y = Q p →
        ∀ z ∈ cappedUnitDirections, H p z = Q p →
          z.1 = y.1 ∧ (z.2 = y.2 ∨ z.2 = -y.2) := by
  intro k H Q
  obtain ⟨hρ,_,_,_,hk,_⟩ := moving_stationary_branch hRoot (k := k) rfl
  let G := jointSeparation rho (0,k,k)
  have hG : 0 < G := by
    obtain ⟨_,_,hg,_⟩ := moving_joint_profile_extension (w := k) (q := k) hρ hk.ne'
    simpa [G, movingCap] using hg
  obtain ⟨_,_,_,_,_,hShared,_⟩ := moving_cap_contact_multiplier hRoot
  obtain ⟨_,_,α,hα,hJoint⟩ := moving_cap_joint_depth_direction_error hRoot (G/2) (half_pos hG)
  filter_upwards [hShared,hJoint] with p hS hJ
  intro ht y hy hyMin z hz hzMin
  obtain ⟨a,ha,haMin,hAll⟩ := hS ht
  obtain ⟨b,hb,hbMin,hMu,hComp,_,hApprox⟩ := hJ ht
  have hSame (w : (ℝ × ℝ) × (ℝ × ℝ)) (hw : w ∈ cappedUnitDirections) (hwMin : H p w = Q p) :
      w.1 = b.1 := ((hAll w hw hwMin).1).trans ((hAll b hb hbMin).1).symm
  have hAxis (w : (ℝ × ℝ) × (ℝ × ℝ)) (hw : w ∈ cappedUnitDirections) (hwMin : H p w = Q p) :
      w.2 = b.2 ∨ w.2 = -b.2 := by
    have hLess : H p w < Q p+α*p.1^2 := by
      rw [hwMin]
      exact lt_add_of_pos_right _ (mul_pos hα (sq_pos_of_pos ht))
    have hBound := (hApprox w hw hLess).2
    let x := scaledDepth p.1 b.1
    let μ := (movingGradient rho (p,x)).2
    let B := ((b.2.1*w.2.2-b.2.2*w.2.1)/p.1)^2
    change μ*(x.1-x.2) = 0 at hComp
    have hComp' : μ*(x.2-x.1) = 0 := by linear_combination -hComp
    change
      |(H p w-Q p)/p.1^2 -
        (μ*((scaledDepth p.1 w.1).2-(scaledDepth p.1 w.1).1) +
         5*anchorScaleCoefficient rho 1*((scaledDepth p.1 w.1).1-x.1)^2 +
         radialCoefficient rho rho 1*((scaledDepth p.1 w.1).2-x.2)^2 + G*B)| ≤
      G/2*(((scaledDepth p.1 w.1).1-x.1)^2+((scaledDepth p.1 w.1).2-x.2)^2+B) at hBound
    rw [hwMin, hSame w hw hwMin] at hBound
    change |(Q p-Q p)/p.1^2 - (μ*(x.2-x.1)+_*(x.1-x.1)^2+_*(x.2-x.2)^2+G*B)| ≤
      G/2*((x.1-x.1)^2+(x.2-x.2)^2+B) at hBound
    simp only [hComp', sub_self, zero_div, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add,
      zero_sub, abs_neg] at hBound
    have hB : B = 0 := by
      by_contra! hNe
      have hp : 0 < B := (sq_nonneg _).lt_of_ne' hNe
      have hf := mul_pos hG hp
      rw [abs_of_pos hf] at hBound
      linarith only [hBound,hf]
    have hNum : b.2.1*w.2.2-b.2.2*w.2.1 = 0 := by
      have hDiv := sq_eq_zero_iff.mp hB
      exact (div_eq_zero_iff.mp hDiv).resolve_right ht.ne'
    exact antipodal_of_det_zero hb.2 hw.2 hNum
  refine ⟨(hSame z hz hzMin).trans (hSame y hy hyMin).symm, ?_⟩
  rcases hAxis y hy hyMin with hy' | hy' <;>
    rcases hAxis z hz hzMin with hz' | hz' <;> simp [hy', hz']

open MovingCapWeakGap.ContactOffsetJointDistribution

/-- Push the original conditional depth and angle measure forward in the contact-offset chart. -/
def contactOffsetObservation (A D G t : ℝ)
    (H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (Q ε : ℝ)
    (y : (ℝ × ℝ) × (ℝ × ℝ)) : Measure (ℝ × ℝ × ℝ) :=
  let C := A+D
  let a := A*D/C
  let x := scaledDepth t y.1
  let raw (z : (ℝ × ℝ) × ℝ) :=
    let d := angleDirection y.2 z.2
    (scaledDepth t z.1,(y.2.1*d.2-y.2.2*d.1)/t)
  let f := contactOffsetChart A D (Real.sqrt (a/ε)) (Real.sqrt (C/ε)) (Real.sqrt (G/ε)) x
  let samples := contactSamples H y.2 (Q+ε*t^2)
  let measure := (volume : Measure (ℝ × ℝ)).prod
    ((volume : Measure ℝ).restrict (Ioc (-(Real.pi/2)) (3*Real.pi/2)))
  (measure.restrict samples).map (f ∘ raw)

private theorem contactOffsetObservation_neg (rho A D G : ℝ) (p : ℝ × ℝ) (ε : ℝ)
    (y : (ℝ × ℝ) × (ℝ × ℝ)) :
    contactOffsetObservation A D G p.1 (contactHessian rho p) (contactInfimum rho p) ε (y.1,-y.2) =
      contactOffsetObservation A D G p.1 (contactHessian rho p) (contactInfimum rho p) ε y := by
  unfold contactOffsetObservation contactHessian
  simp only [contactSamples_neg, signed_angle_neg]

private theorem contactOffsetObservation_eq (rho A D G : ℝ) (p : ℝ × ℝ) (ε : ℝ)
    {y z : (ℝ × ℝ) × (ℝ × ℝ)}
    (hDepth : z.1 = y.1) (hAxis : z.2 = y.2 ∨ z.2 = -y.2) :
    contactOffsetObservation A D G p.1 (contactHessian rho p) (contactInfimum rho p) ε z =
      contactOffsetObservation A D G p.1 (contactHessian rho p) (contactInfimum rho p) ε y := by
  rcases hAxis with hAxis | hAxis
  · rw [Prod.ext hDepth hAxis]
  · rw [show z = (y.1,-y.2) from Prod.ext hDepth hAxis]
    exact contactOffsetObservation_neg rho A D G p ε y

/-- Nearby attaining optimizers induce the same signed pushforward at any threshold. -/
theorem moving_cap_contact_observation_independent :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap,weight,depth,dir) := input
      lineHessian (normalizeCost 1 0 weight cap) depth dir
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,y.1,y.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
      ∀ y ∈ cappedUnitDirections, H p y = Q p →
        ∀ z ∈ cappedUnitDirections, H p z = Q p →
          z.1 = y.1 ∧ (z.2 = y.2 ∨ z.2 = -y.2) ∧
            ∀ ε, contactOffsetObservation A D G p.1 (H p) (Q p) ε z =
              contactOffsetObservation A D G p.1 (H p) (Q p) ε y := by
  intro readH rho hRoot A D k G H Q
  filter_upwards [attaining_optimizer_axis hRoot] with p hp
  intro ht y hy hyMin z hz hzMin
  obtain ⟨hDepth,hAxis⟩ := hp ht y hy hyMin z hz hzMin
  exact ⟨hDepth,hAxis,fun ε => contactOffsetObservation_eq rho A D G p ε hDepth hAxis⟩

set_option maxHeartbeats 1200000 in
/-- Every attaining choice has the finite-offset event bound at every sufficiently late path point. -/
theorem moving_cap_contact_offset_law_every_optimizer :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap,weight,depth,dir) := input
      lineHessian (normalizeCost 1 0 weight cap) depth dir
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := A*D/(A+D)
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,y.1,y.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ W : ℝ → ℝ, W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      (∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
          ∀ z ∈ cappedUnitDirections, H p z = Q p →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      ∀ {t Wcap threshold : ℝ → ℝ} {κ : ℝ},
        Tendsto (fun i => (t i,Wcap i)) (𝓝[>] 0) (𝓝 (0,k)) →
        Tendsto threshold (𝓝[>] 0) (𝓝 0) →
        (∀ᶠ i in 𝓝[>] 0, 0 < t i ∧ 0 < threshold i) →
        Tendsto (fun i => (Wcap i-W (t i))/Real.sqrt (threshold i)) (𝓝[>] 0) (𝓝 κ) →
        ∀ η > 0, ∀ᶠ i in 𝓝[>] 0,
          let p := (t i, Wcap i)
          let ε := threshold i
          (∃ y ∈ cappedUnitDirections, H p y = Q p) ∧
          ∀ y ∈ cappedUnitDirections, H p y = Q p →
            let ν := contactOffsetObservation A D G p.1 (H p) (Q p) ε y
            0 < ν.real univ ∧ ∀ E, MeasurableSet E →
              |ν.real E / ν.real univ - contactOffsetProbability (Real.sqrt a*κ) E| ≤ η := by
  intro readH rho hRoot A D a k G H Q
  obtain ⟨W,hW,hSmooth,hContact,hLaw⟩ := moving_cap_contact_offset_joint_distribution hRoot
  refine ⟨W,hW,hSmooth,hContact,?_⟩
  intro t Wcap threshold κ hPath hThreshold hPos hOffset η hη
  have hAll := hPath.eventually (moving_cap_contact_observation_independent hRoot)
  filter_upwards [hPos,hLaw hPath hThreshold hPos hOffset η hη,hAll] with i hi hAt hSame
  intro p ε
  obtain ⟨y,hy,hyMin,hCheck⟩ := hAt
  refine ⟨⟨y,hy,hyMin⟩,fun z hz hzMin => ?_⟩
  have hEqual := (hSame hi.1 y hy hyMin z hz hzMin).2.2 ε
  rw [hEqual]
  exact hCheck

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactOptimizerInvariantLaw
