/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchDisagreement
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchDisagreement
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Positive-measure disagreement between the two inverse angular branches of actual moving-cap Hessians. -/
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSignedDensity
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The two inverse angular branches can cross one Hessian threshold separately. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreement
open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactRegularity MovingCapWeakGap.ContactCurve
open JointDirectionReduction
open private outerScaledMixed outerScaledMixed_zero anchorSeparation_zero_eq from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction
open private movingScaledMixed from D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile

noncomputable section Proof

private theorem mixed_at_zero (rho w r q : ℝ) :
    movingJointMixed rho (movingCap rho (0,w,r,q)) w (0,r,q) =
      r*(rho*(q-w))*(-76+106*rho-72*rho^2)/(2*(1-rho)^2) := by
  unfold movingJointMixed
  rw [outerScaledMixed_zero, add_zero]
  simp [movingScaledMixed, movingCap]
  ring

private theorem separation_at_zero {rho w r q k : ℝ} (hrho : rho < 1) :
    jointSeparation (movingCap rho (0,w,r,q)) (0,r,q) =
      jointSeparation rho (0,k,k) := by
  simp only [movingCap, zero_mul, sub_zero, div_one, jointSeparation,
    zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero]
  rw [anchorSeparation_zero_eq hrho, anchorSeparation_zero_eq hrho]

private theorem cross_detects_a_branch
    {D₁ D₂ B₁ B₂ u v : ℝ} (hUV : u^2+v^2 = 1) (hCross : D₁*B₂-D₂*B₁ ≠ 0) :
    D₁*u*v + B₁*(v^2-u^2) ≠ 0 ∨ D₂*u*v + B₂*(v^2-u^2) ≠ 0 := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := h
  have hProd : (D₁*B₂-D₂*B₁)*(u*v) = 0 := by
    linear_combination B₂*h₁-B₁*h₂
  have hSq : (D₁*B₂-D₂*B₁)*(v^2-u^2) = 0 := by
    linear_combination D₁*h₂-D₂*h₁
  have hu := (mul_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left hCross))
  have hv := (mul_eq_zero.mp hSq).resolve_left hCross
  rcases hu with rfl|rfl <;> nlinarith

open private moving_joint_mixed_smooth from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactRegularity

private theorem scaled_commutator_limit {rho k h : ℝ} (hRho : rho ∈ Ioo 0 1)
    (hk : 0 < k) (hh : 0 < h) :
    let sep (q t : ℝ) := jointSeparation (movingCap rho (t,k,k,q)) (t,k,q)
    let mix (q t : ℝ) := movingJointMixed rho (movingCap rho (t,k,k,q)) k (t,k,q)
    let contrast (t : ℝ) :=
      sep (k+h) t * mix (k+2*h) t - sep (k+2*h) t * mix (k+h) t
    let constant := jointSeparation rho (0,k,k) * k * h * rho *
      (-76+106*rho-72*rho^2) / (2*(1-rho)^2)
    Tendsto contrast (𝓝[>] 0) (𝓝 constant) ∧ constant < 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), contrast t < 0 := by
  intro sep mix contrast constant
  have path (q : ℝ) : ContinuousAt (fun t : ℝ => (t,k,k,q)) 0 := by fun_prop
  have sepCont (q : ℝ) : ContinuousAt (sep q) 0 :=
    (moving_joint_profile_smooth (w := k) (q := q) hRho hk.ne').2.1.continuousAt.comp_of_eq (path q) rfl
  have mixCont (q : ℝ) : ContinuousAt (mix q) 0 :=
    (moving_joint_mixed_smooth (w := k) (q := q) hRho hk.ne').continuousAt.comp_of_eq (path q) rfl
  have hCont : ContinuousAt contrast 0 :=
    ((sepCont _).mul (mixCont _)).sub ((sepCont _).mul (mixCont _))
  have hValue : contrast 0 = constant := by
    dsimp only [contrast,sep,mix,constant]
    rw [separation_at_zero (k := k) hRho.2, separation_at_zero (k := k) hRho.2,
      mixed_at_zero, mixed_at_zero]
    ring
  have hSep : 0 < jointSeparation rho (0,k,k) := by
    have h := (moving_joint_profile_smooth (w := k) (q := k) hRho hk.ne').2.2.1
    rwa [separation_at_zero (k := k) hRho.2] at h
  have hPoly : -76+106*rho-72*rho^2 < 0 := by
    nlinarith [sq_nonneg (rho-3/4), hRho.1]
  have hDen : 0 < 2*(1-rho)^2 := mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hRho.2))
  have hNeg : constant < 0 := by
    dsimp only [constant]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos (mul_pos (mul_pos hSep hk) hh) hRho.1) hPoly) hDen
  have hLimit : Tendsto contrast (𝓝[>] 0) (𝓝 constant) :=
    hValue ▸ hCont.tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨hLimit, hNeg, hLimit.eventually (Iio_mem_nhds hNeg)⟩

open MovingCapWeakGap.ContactSublevelVolume
open QuarticDepthInfima FixedCapWeakGap WeightedCappedLimit FixedCapAnchorRadial
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition SignedDirectionGain
open private direction_basis_image from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.GlobalDirectionGain
open private coordinateMixed from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
open private jointSeparation_exact from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction
open private moving_joint_mixed_exact from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile

private theorem angle_in_basis (u v θ : ℝ) :
    angleDirection (u • meanDirection + v • gapDirection) θ =
      (u * Real.cos θ - v * Real.sin θ) • meanDirection +
      (v * Real.cos θ + u * Real.sin θ) • gapDirection := by
  apply Prod.ext <;>
    dsimp [angleDirection, meanDirection, gapDirection] <;> ring

private theorem unequal_at_one_depth {rho k h : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0)
    (hk : 0 < k) (hh : 0 < h) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ d : ℝ × ℝ, euclideanSquare d = 1 →
      let H := contactHessian rho (t,k)
      let theta := Real.arcsin t
      let q₁ := k+h
      let q₂ := k+2*h
      ∃ q ∈ ({q₁,q₂} : Set ℝ),
        depths (t,k,q) ∈ depthTriangle 1 ∧
        H (depths (t,k,q), angleDirection d theta) ≠
          H (depths (t,k,q), angleDirection d (Real.pi-theta)) := by
  let F := 𝓝[>] (0 : ℝ)
  have hCap : ∀ᶠ t in F, capAt rho (t,k) ∈ Ioo 0 1 ∧ 0 < 1-t*k := by
    have hPath : Tendsto (fun t : ℝ => (t,k)) F (𝓝 ((0,k) : ℝ × ℝ)) :=
      (show ContinuousAt (fun t : ℝ => (t,k)) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
    exact hPath.eventually (capAt_admissible hRho)
  have hSmall : ∀ᶠ t in F, t < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hDepth (q : ℝ) : ∀ᶠ t in F, t*(k+q) < 1 := by
    have hC : ContinuousAt (fun t : ℝ => t*(k+q)) 0 := by fun_prop
    exact mem_nhdsWithin_of_mem_nhds (hC.eventually (Iio_mem_nhds (by simp)))
  have hCross := (scaled_commutator_limit hRho hk hh).2.2
  filter_upwards [hCross,hCap,hPos,hSmall,hDepth (k+h),hDepth (k+2*h)] with
    t hCross hCap ht ht1 hf₁ hf₂
  intro d hd H theta q₁ q₂
  set c := capAt rho (t,k) with hc
  have hContact : c*(1-t*k) = rho := by
    rw [hc]
    exact div_mul_cancel₀ rho hCap.2.ne'
  have hfeas₁ : depths (t,k,q₁) ∈ depthTriangle 1 :=
    depthTriangle_of_scaled ht hk (by dsimp [q₁]; linarith) hf₁
  have hfeas₂ : depths (t,k,q₂) ∈ depthTriangle 1 :=
    depthTriangle_of_scaled ht hk (by dsimp [q₂]; linarith) hf₂
  obtain ⟨⟨u,v⟩,huv,rfl⟩ : d ∈
      (fun p : ℝ × ℝ => p.1 • meanDirection + p.2 • gapDirection) ''
        {p : ℝ × ℝ | euclideanSquare p = 1} :=
    direction_basis_image.symm ▸ hd
  change u^2+v^2 = 1 at huv
  let D (q : ℝ) := jointSeparation c (t,k,q)
  let B (q : ℝ) := t^2*movingJointMixed rho c k (t,k,q)
  have hCross' : D q₁*B q₂-D q₂*B q₁ ≠ 0 := by
    change D q₁ * (t^2*_) - D q₂ * (t^2*_) ≠ 0
    subst c
    dsimp only [D, q₁, q₂]
    change 0 > _ at hCross
    have hNeg := mul_neg_of_pos_of_neg (sq_pos_of_pos ht) hCross
    apply ne_of_lt
    simp only [capAt, movingCap] at hNeg ⊢
    convert hNeg using 1; ring
  have hSin : Real.sin theta = t := Real.sin_arcsin (by linarith) ht1.le
  have hCos : Real.cos theta ≠ 0 := by
    change Real.cos (Real.arcsin t) ≠ 0
    rw [Real.cos_arcsin]
    exact (Real.sqrt_pos.2 (by nlinarith [mul_pos (sub_pos.2 ht1) (show 0 < 1+t by linarith)])).ne'
  have hDifference (q : ℝ) (hq : depths (t,k,q) ∈ depthTriangle 1)
      (h : D q*u*v + B q*(v^2-u^2) ≠ 0) :
      H (depths (t,k,q), angleDirection (u • meanDirection + v • gapDirection) theta) ≠
      H (depths (t,k,q), angleDirection (u • meanDirection + v • gapDirection) (Real.pi-theta)) := by
    let f := normalizeCost 1 0 (t^5) c
    let x := depths (t,k,q)
    change lineHessian f x _ ≠ lineHessian f x _
    have hcap : c ∈ Icc 0 1 := ⟨hCap.1.1.le,hCap.1.2.le⟩
    have hD : lineHessian f x meanDirection - lineHessian f x gapDirection = D q :=
      jointSeparation_exact hCap.1 ht hk hq
    have hB : coordinateMixed f x = B q :=
      moving_joint_mixed_exact hCap.1 hRoot hContact ht hk hq
    rw [angle_in_basis, angle_in_basis, Real.cos_pi_sub, Real.sin_pi_sub]
    rw [recovery_basis_quadratic hcap hq, recovery_basis_quadratic hcap hq, hB]
    apply sub_ne_zero.mp
    have hEq :
        (lineHessian f x meanDirection * (u * Real.cos theta - v * Real.sin theta)^2 +
          2 * B q * (u * Real.cos theta - v * Real.sin theta) *
            (v * Real.cos theta + u * Real.sin theta) +
          lineHessian f x gapDirection * (v * Real.cos theta + u * Real.sin theta)^2) -
        (lineHessian f x meanDirection * (u * -Real.cos theta - v * Real.sin theta)^2 +
          2 * B q * (u * -Real.cos theta - v * Real.sin theta) *
            (v * -Real.cos theta + u * Real.sin theta) +
          lineHessian f x gapDirection * (v * -Real.cos theta + u * Real.sin theta)^2) =
          -4 * Real.cos theta * Real.sin theta * (D q*u*v+B q*(v^2-u^2)) := by
      rw [← hD]
      ring
    rw [hEq,hSin]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hCos) ht.ne') h
  rcases cross_detects_a_branch huv hCross' with h | h
  · exact ⟨q₁, by simp, hfeas₁, hDifference q₁ hfeas₁ h⟩
  · exact ⟨q₂, by simp, hfeas₂, hDifference q₂ hfeas₂ h⟩

open MeasureTheory
open MovingCapWeakGap.ContactSignedDensity
open private restoredDepth from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSignedDensity
open private angleDirection_unit from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSublevelVolume

private theorem separating_level_of_unequal {a b : ℝ} (h : a ≠ b) :
    min a b < (a+b)/2 ∧ (a+b)/2 < max a b := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
    constructor <;> linarith
  · rw [min_eq_right hlt.le, max_eq_left hlt.le]
    constructor <;> linarith

private theorem midpoint_has_positive_volume {rho t w r q : ℝ} {d : ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0) (ht : 0 < t) (ht1 : t < 1)
    (hCap : capAt rho (t,w) ∈ Ioo 0 1) (hd : euclideanSquare d = 1)
    (hx : depths (t,r,q) ∈ depthTriangle 1) (hUpper : (depths (t,r,q)).2 < 1)
    (hNe : contactHessian rho (t,w) (depths (t,r,q), angleDirection d (Real.arcsin t)) ≠
      contactHessian rho (t,w) (depths (t,r,q), angleDirection d (Real.pi-Real.arcsin t))) :
    let H := contactHessian rho (t,w)
    let a (b : ℝ) := Real.arcsin (t*b)
    let c (b : ℝ) := Real.pi-a b
    let bound := (H (depths (t,r,q),angleDirection d (a 1)) +
      H (depths (t,r,q),angleDirection d (c 1)))/2
    let gate := contactSamples H d bound
    let plus := branchGate t a gate
    let minus := branchGate t c gate
    contactInfimum rho (t,w) < bound ∧
      0 < (volume : Measure ((ℝ × ℝ) × ℝ)) ((plus \ minus) ∪ (minus \ plus)) := by
  intro H a c bound gate plus minus
  let z₀ : (ℝ × ℝ) × ℝ := ((r,q),1)
  let restore (z : (ℝ × ℝ) × ℝ) := depths (t,z.1)
  let P (f : ℝ → ℝ) (z : (ℝ × ℝ) × ℝ) := H (restore z,angleDirection d (f z.2))
  have ha : Continuous a := by unfold a; fun_prop
  have hc : Continuous c := by unfold c; fun_prop
  have hRestore : Continuous restore := by unfold restore depths; fun_prop
  have hCapClosed : capAt rho (t,w) ∈ Icc 0 1 := ⟨hCap.1.le,hCap.2.le⟩
  have hC (f : ℝ → ℝ) (hf : Continuous f) : ContinuousAt (P f) z₀ := by
    let embed (z : (ℝ × ℝ) × ℝ) := (capAt rho (t,w),restore z,angleDirection d (f z.2))
    have hMap : Continuous embed := by dsimp [embed,angleDirection]; fun_prop
    have hH := normalizedHessian_continuousAt (α := 1) (β := 0) (γ := t^5)
      (d := angleDirection d (f z₀.2)) (mem_rationalDomain hCapClosed hx)
    exact hH.comp (x := z₀) hMap.continuousAt
  have hne : P a z₀ ≠ P c z₀ := by simpa [P,restore,z₀,a,c,H] using hNe
  have hL : bound = (P a z₀ + P c z₀)/2 := rfl
  have hEach (f : ℝ → ℝ) : contactInfimum rho (t,w) ≤ P f z₀ := by
    exact csInf_le (hessian_bddBelow hRoot hCap ht)
      ⟨(restore z₀,angleDirection d (f z₀.2)),⟨hx,angleDirection_unit hd _⟩,rfl⟩
  have hSep := separating_level_of_unequal hne
  refine ⟨(le_min (hEach a) (hEach c)).trans_lt (hL ▸ hSep.1), ?_⟩
  have hFeas : ∀ᶠ z in 𝓝 z₀, restore z ∈ depthTriangle 1 := by
    have hLow : ∀ᶠ z in 𝓝 z₀, 0 < (restore z).1 :=
      hRestore.continuousAt.fst.eventually (Ioi_mem_nhds hx.1)
    have hOrder : ∀ᶠ z in 𝓝 z₀, (restore z).1 < (restore z).2 :=
      hRestore.continuousAt.fst.eventually_lt hRestore.continuousAt.snd hx.2.1
    have hHigh : ∀ᶠ z in 𝓝 z₀, (restore z).2 < 1 :=
      hRestore.continuousAt.snd.eventually (Iio_mem_nhds hUpper)
    filter_upwards [hLow,hOrder,hHigh] with z hl ho hh
    exact ⟨hl,ho,hh.le⟩
  have hRange : ∀ᶠ z in 𝓝 z₀, |t*z.2| < 1 := by
    have hContinuous : Continuous (fun z : (ℝ × ℝ) × ℝ => |t*z.2|) := by fun_prop
    exact hContinuous.continuousAt.eventually (Iio_mem_nhds (by simpa [z₀, abs_of_pos ht]))
  have hMem (f : ℝ → ℝ) (z : (ℝ × ℝ) × ℝ) :
      z ∈ branchGate t f gate ↔ |t*z.2| < 1 ∧ restore z ∈ depthTriangle 1 ∧ P f z < bound := by
    have hDepth : ((1-t*(z.1.2+z.1.1),1-t*(z.1.2-z.1.1)) : ℝ × ℝ) = restore z := by
      apply Prod.ext <;> dsimp [restore,depths] <;> ring
    simp [branchGate, restoredDepth, gate, contactSamples, hDepth, P]
  apply Measure.measure_pos_of_mem_nhds volume (x := z₀)
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hBelow : ∀ᶠ z in 𝓝 z₀, P a z < bound :=
      (hC a ha).eventually (Iio_mem_nhds (by rw [hL]; linarith))
    have hAbove : ∀ᶠ z in 𝓝 z₀, bound < P c z :=
      (hC c hc).eventually (Ioi_mem_nhds (by rw [hL]; linarith))
    filter_upwards [hFeas,hRange,hBelow,hAbove] with z hf ht hz hz'
    exact Or.inl ⟨(hMem a z).2 ⟨ht,hf,hz⟩, fun b => (not_lt_of_ge hz'.le) ((hMem c z).1 b).2.2⟩
  · have hBelow : ∀ᶠ z in 𝓝 z₀, P c z < bound :=
      (hC c hc).eventually (Iio_mem_nhds (by rw [hL]; linarith))
    have hAbove : ∀ᶠ z in 𝓝 z₀, bound < P a z :=
      (hC a ha).eventually (Ioi_mem_nhds (by rw [hL]; linarith))
    filter_upwards [hFeas,hRange,hBelow,hAbove] with z hf ht hz hz'
    exact Or.inr ⟨(hMem c z).2 ⟨ht,hf,hz⟩, fun b => (not_lt_of_ge hz'.le) ((hMem a z).1 b).2.2⟩

/-- At the contact offset, one of two interior depth samples gives a midpoint threshold
for which exactly one inverse angle passes the Hessian condition on a set of positive volume. -/
theorem moving_cap_contact_branches_disagree :
    let read (input : (ℝ × ℝ) × ℝ) := angleDirection input.1 input.2
    ∀ {rho h : ℝ}, anchorRadialNumerator rho = 0 → 0 < h →
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ d : ℝ × ℝ, euclideanSquare d = 1 →
      ∃ q ∈ ({k+h,k+2*h} : Set ℝ),
        let H := contactHessian rho (t,k)
        let a (b : ℝ) := Real.arcsin (t*b)
        let c (b : ℝ) := Real.pi-a b
        let bound := (H (depths (t,k,q),read (d,a 1)) +
          H (depths (t,k,q),read (d,c 1)))/2
        let gate : Set ((ℝ × ℝ) × ℝ) :=
          {z | z.1 ∈ depthTriangle 1 ∧ H (z.1,read (d,z.2)) < bound}
        let plus := branchGate t a gate
        let minus := branchGate t c gate
        contactInfimum rho (t,k) < bound ∧
          0 < (volume : Measure ((ℝ × ℝ) × ℝ)) ((plus \ minus) ∪ (minus \ plus)) := by
  intro read rho h hRoot hh k
  obtain ⟨hRho,_,_,_,hk,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  let F := 𝓝[>] (0 : ℝ)
  have hCap : ∀ᶠ t in F, capAt rho (t,k) ∈ Ioo 0 1 := by
    have hPath : Tendsto (fun t : ℝ => (t,k)) F (𝓝 ((0,k) : ℝ × ℝ)) :=
      (show ContinuousAt (fun t : ℝ => (t,k)) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
    exact (hPath.eventually (capAt_admissible hRho)).mono fun _ hAt => hAt.1
  have hSmall : ∀ᶠ t in F, t < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  filter_upwards [unequal_at_one_depth hRho hRoot hk hh,hCap,hSmall,hPos] with
    t hDiff hCap ht1 ht
  intro d hd
  obtain ⟨q,hq,hx,hne⟩ := hDiff d hd
  have hQ : k < q := by
    have hChoice : q = k + h ∨ q = k + 2*h := by
      simpa only [mem_insert_iff, mem_singleton_iff] using hq
    rcases hChoice with rfl | rfl <;> linarith
  refine ⟨q,hq,?_⟩
  have hUpper : (depths (t,k,q)).2 < 1 := by
    have hm := mul_lt_mul_of_pos_left hQ ht
    dsimp [depths]
    linarith
  exact midpoint_has_positive_volume hRoot ht ht1 hCap hd hx hUpper hne

end Proof

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreement
